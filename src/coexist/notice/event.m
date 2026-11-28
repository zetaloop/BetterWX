#import <AppKit/AppKit.h>
#import <Security/Security.h>
#import <UserNotifications/UserNotifications.h>
#import <objc/message.h>
#import <objc/runtime.h>
#include <bsm/libbsm.h>
#include <dlfcn.h>
#include <mach/message.h>
#include <unistd.h>

#define NATIVE __attribute__((visibility("hidden")))
extern NATIVE id chatKey, uniqueKey;
extern NATIVE const struct __CFString metadataKey, chatName, identifierFormat, emptyIdentifier;
extern NATIVE const char *entry;
extern NATIVE const struct objc_class notificationClass;
extern id initNotificationService(id, SEL) NATIVE;
extern void notificationAction(id, SEL, id, id, void *) NATIVE;
extern id objc_retain(id);
extern id objc_autorelease(id);

typedef CFDataRef (*Receive)(CFMessagePortRef, SInt32, CFDataRef, void *,
                             const mach_msg_audit_trailer_t *, uintptr_t);
extern CFMessagePortRef _CFMessagePortCreateLocalEx(CFAllocatorRef, CFStringRef, Boolean,
                                                    uintptr_t, Receive, CFMessagePortContext *, Boolean *);
extern CFMessagePortRef CFMessagePortCreatePerProcessRemote(CFAllocatorRef, CFStringRef, CFIndex);
extern OSStatus SecCodeCreateWithAuditToken(const audit_token_t *, SecCSFlags, SecCodeRef *);

#define FUNCTIONS(X) \
    X(_CFMessagePortCreateLocalEx) X(CFMessagePortCreateRunLoopSource) \
    X(CFMessagePortCreatePerProcessRemote) X(CFMessagePortSendRequest) \
    X(SecCodeCreateWithAuditToken) X(SecCodeCheckValidity) X(SecCodeCopyPath) \
    X(audit_token_to_euid) X(audit_token_to_pid) X(object_getClass) X(sel_registerName)
#define INDEX(name) index_##name,
#define NAME(name) #name "\0"
enum { FUNCTIONS(INDEX) apiCount };
struct System { void *slots[apiCount]; };
#define API(system, name) ((__typeof__(&name))(system)->slots[index_##name])
#define SELECTOR(system, name) API(system, sel_registerName)(name)
#define MESSAGE(type, ...) ((type (*)(id, SEL, ##__VA_ARGS__))objc_msgSend)

static bool load(struct System *system, unsigned count) {
    static const char names[] = FUNCTIONS(NAME);
    const char *name = names;
    for (unsigned i=0; i<count; i++) {
        system->slots[i] = dlsym(RTLD_DEFAULT, name);
        if (!system->slots[i]) return false;
        while (*name++) {}
    }
    return true;
}

static id metadata(void) { return (id)&metadataKey; }

id copyNotificationIdentifier(id raw) {
    unsigned char letter = entry[0];
    return objc_retain([NSString stringWithFormat:(id)&identifierFormat,
                       raw ?: (id)&emptyIdentifier, (int)letter]);
}

id notificationUserInfo(id cls, SEL command, id const *values, id const *names, uintptr_t count) {
    id tag = objc_getAssociatedObject(uniqueKey, &chatKey);
    id objects[] = {values[0], values[1], tag};
    id taggedKeys[] = {names[0], names[1], metadata()};
    return [NSDictionary dictionaryWithObjects:objects forKeys:taggedKeys count:tag ? 3 : 2];
}

static BOOL current(id tag) {
    return [objc_getAssociatedObject(uniqueKey, &chatKey) isEqual:tag];
}

static BOOL sibling(struct System *system, const audit_token_t *audit) {
    if (API(system, audit_token_to_euid)(*audit) != geteuid()) return NO;
    SecCodeRef code;
    if (API(system, SecCodeCreateWithAuditToken)(audit, 0, &code)) return NO;
    CFURLRef path = NULL;
    OSStatus result = API(system, SecCodeCheckValidity)(code, 0, NULL);
    if (!result) result = API(system, SecCodeCopyPath)(code, 0, &path);
    CFRelease(code);
    if (result || !path) return NO;
    SEL reference = SELECTOR(system, "fileReferenceURL");
    BOOL same = [MESSAGE(id)((NSURL *)path, reference)
                 isEqual:MESSAGE(id)(NSBundle.mainBundle.bundleURL, reference)];
    CFRelease(path);
    return same;
}

static CFStringRef channel(void) {
    return CFBundleGetIdentifier(CFBundleGetMainBundle());
}

static void forward(UNNotificationResponse *response, NSData *tag) {
    if (!tag || CFGetTypeID((CFTypeRef)tag) != CFDataGetTypeID() ||
        tag.length != sizeof(audit_token_t) + 16) return;
    struct System system;
    if (!load(&system, apiCount)) return;
    BOOL reply = [response isKindOfClass:UNTextInputNotificationResponse.class];
    audit_token_t audit;
    CFDataGetBytes((CFDataRef)tag, CFRangeMake(0, sizeof audit), (UInt8 *)&audit);
    pid_t pid = API(&system, audit_token_to_pid)(audit);
    if (pid <= 0 || pid == getpid()) return;
    CFMessagePortRef target = API(&system, CFMessagePortCreatePerProcessRemote)(NULL, channel(), pid);
    if (!target) return;
    if (sibling(&system, &audit)) {
        NSData *body = MESSAGE(NSData *, id, BOOL, NSError **)(
            objc_getClass("NSKeyedArchiver"),
            SELECTOR(&system, "archivedDataWithRootObject:requiringSecureCoding:error:"),
            response, YES, NULL);
        if (body) {
            id const *application = dlsym(RTLD_DEFAULT, "NSApp");
            SEL yield = SELECTOR(&system, "yieldActivationToApplication:");
            if (!reply && application && [*application respondsToSelector:yield]) {
                id peer = [NSRunningApplication runningApplicationWithProcessIdentifier:pid];
                if (peer) MESSAGE(void, SEL, id, BOOL)(
                    *application, SELECTOR(&system, "performSelectorOnMainThread:withObject:waitUntilDone:"),
                    yield, peer, YES);
            }
            API(&system, CFMessagePortSendRequest)(target, 0, (CFDataRef)body, 1, 0, NULL, NULL);
        }
    }
    CFRelease(target);
}

id retainNotificationForResponse(UNNotificationResponse *response, void (^complete)(void)) {
    UNNotification *notification = response.notification;
    id tag = notification.request.content.userInfo[metadata()];
    if (current(tag)) return objc_retain(notification);
    forward(response, tag);
    if (complete) complete();
    return nil;
}

static CFDataRef receiveNotification(CFMessagePortRef endpoint, SInt32 messageID, CFDataRef body, void *context,
                                     const mach_msg_audit_trailer_t *trailer, uintptr_t reserved) {
    if (!body || !trailer || trailer->msgh_trailer_type != MACH_MSG_TRAILER_FORMAT_0 ||
        trailer->msgh_trailer_size < sizeof *trailer) return NULL;
    struct System system;
    if (!load(&system, apiCount) || !sibling(&system, &trailer->msgh_audit)) return NULL;
    UNNotificationResponse *response = MESSAGE(id, Class, NSData *, NSError **)(
        NSKeyedUnarchiver.class, SELECTOR(&system, "unarchivedObjectOfClass:fromData:error:"),
        objc_getClass("UNNotificationResponse"), (NSData *)body, NULL);
    if (!response) return NULL;
    UNUserNotificationCenter *center = UNUserNotificationCenter.currentNotificationCenter;
    id service = center.delegate;
    if (service && API(&system, object_getClass)(service) == (Class)&notificationClass)
        notificationAction(service, NULL, center, response, NULL);
    return NULL;
}

static void registerPort(void) {
    struct System system;
    if (!load(&system, index_CFMessagePortCreateRunLoopSource + 1)) return;
    CFMessagePortRef local = API(&system, _CFMessagePortCreateLocalEx)(
        NULL, channel(), true, 0, receiveNotification, NULL, NULL);
    if (!local) return;
    CFRunLoopSourceRef source = API(&system, CFMessagePortCreateRunLoopSource)(NULL, local, 0);
    CFRelease(local);
    if (source) {
        CFRunLoopAddSource(CFRunLoopGetMain(), source, kCFRunLoopCommonModes);
        CFRelease(source);
    }
}

id initializeNotificationService(id service, SEL command) {
    CFStringRef original = &chatName;
    CFStringRef *chat = (CFStringRef *)&chatKey;
    if (__atomic_load_n(chat, __ATOMIC_ACQUIRE) == original) {
        CFStringRef name = (CFStringRef)copyNotificationIdentifier((id)original);
        if (name && !__atomic_compare_exchange_n(chat, &original, name, false,
                                                 __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE))
            CFRelease(name);
    }
    id result = initNotificationService(service, command);
    if (result) registerPort();
    return result;
}

@protocol Cleanup
-(void)removeAllNotifications;
-(void)removeDeliveredNotificationsInBackgroundThread:(NSArray *)identifiers;
-(void)removePendingNotificationsInBackgroundThread:(NSArray *)identifiers;
@end
struct Descriptor {
    uintptr_t reserved, size;
    void (*copy)(void *, const void *);
    void (*dispose)(const void *);
    const char *signature;
    uintptr_t layout;
};
extern NATIVE struct Descriptor queryDescriptor, taskDescriptor;

struct Query {
    void *isa;
    int flags, reserved;
    void (*invoke)(struct Query *, NSArray *);
    const void *descriptor;
    NSString *chat;
    id<Cleanup> service;
};
static void filter(struct Query *block, NSArray *rows, BOOL delivered) {
    NSMutableArray *ids = [NSMutableArray array];
    for (NSUInteger i=0,n=rows.count; i<n; ++i) {
        id row = [rows objectAtIndex:i];
        UNNotificationRequest *request = delivered ? [(UNNotification *)row request] : row;
        NSDictionary *info = request.content.userInfo;
        if (![info[chatKey] isEqualToString:block->chat]) continue;
        NSString *key = info[uniqueKey];
        if (key.length) [ids addObject:key];
    }
    if (!ids.count) return;
    if (delivered) [block->service removeDeliveredNotificationsInBackgroundThread:ids];
    else [block->service removePendingNotificationsInBackgroundThread:ids];
}
static void delivered(struct Query *block, NSArray *rows) { filter(block,rows,YES); }
static void pending(struct Query *block, NSArray *rows) { filter(block,rows,NO); }

extern void *_NSConcreteStackBlock[];
struct Batch {
    void *isa;
    int flags, reserved;
    void (*invoke)(struct Batch *);
    const void *descriptor;
    NSArray *identifiers;
};

__attribute__((noinline)) static void clear(struct Batch *batch, SEL selector) {
    UNUserNotificationCenter *center = UNUserNotificationCenter.currentNotificationCenter;
    if (selector) ((void (*)(id, SEL, id))objc_msgSend)(center, selector, batch->identifiers);
    else {
        [center removeAllPendingNotificationRequests];
        [center removeAllDeliveredNotifications];
    }
}
static void clearDelivered(struct Batch *batch) { clear(batch, @selector(removeDeliveredNotificationsWithIdentifiers:)); }
static void clearPending(struct Batch *batch) { clear(batch, @selector(removePendingNotificationRequestsWithIdentifiers:)); }
static void clearAll(struct Batch *batch) { clear(batch, NULL); }

void schedule(id service, SEL command, NSArray *identifiers) {
    void (*worker)(struct Batch *);
    if (command == @selector(removeAllNotifications)) {
        NSApplication.sharedApplication.dockTile.badgeLabel = (id)&emptyIdentifier;
        identifiers = nil;
        worker = clearAll;
    } else {
        worker = command == @selector(removeDeliveredNotificationsInBackgroundThread:) ? clearDelivered : clearPending;
    }
    struct Batch batch = {_NSConcreteStackBlock, (int)0xc2000000, 0, worker, &taskDescriptor, identifiers};
    dispatch_async(dispatch_get_global_queue(0, 0), (dispatch_block_t)&batch);
}

void query(id service, SEL command, NSString *chat) {
    if (!chat.length) return;
    struct Query block = {_NSConcreteStackBlock, (int)0xc2000000, 0, delivered, &queryDescriptor, chat, service};
    UNUserNotificationCenter *center = UNUserNotificationCenter.currentNotificationCenter;
    [center getDeliveredNotificationsWithCompletionHandler:(void (^)(NSArray *))&block];
    block.invoke = pending;
    [center getPendingNotificationRequestsWithCompletionHandler:(void (^)(NSArray *))&block];
}

void removeNotification(id<Cleanup> service, SEL command, NSString *raw) {
    if (!raw.length) return;
    id identifier = objc_autorelease(copyNotificationIdentifier(raw));
    NSArray *identifiers = [NSArray arrayWithObjects:&identifier count:1];
    [service removeDeliveredNotificationsInBackgroundThread:identifiers];
    [service removePendingNotificationsInBackgroundThread:identifiers];
}

extern NATIVE void copyQuery(void *, const void *);
extern NATIVE void disposeQuery(const void *);
extern NATIVE void copyTask(void *, const void *);
extern NATIVE void disposeTask(const void *);

id prepareNotificationService(id service, SEL command) {
    queryDescriptor.reserved = 0;
    queryDescriptor.size = 48;
    queryDescriptor.copy = copyQuery;
    queryDescriptor.dispose = disposeQuery;
    queryDescriptor.signature = "v16@?0@\"NSArray\"8";
    queryDescriptor.layout = 0x200;
    taskDescriptor.reserved = 0;
    taskDescriptor.size = 40;
    taskDescriptor.copy = copyTask;
    taskDescriptor.dispose = disposeTask;
    taskDescriptor.signature = "v8@?0";
    taskDescriptor.layout = 0x100;
    return initializeNotificationService(service, command);
}
