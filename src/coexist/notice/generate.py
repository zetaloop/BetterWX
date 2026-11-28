"""Generate the notification action template with the macOS SDK."""

from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

source = Path(__file__).resolve().parent
with TemporaryDirectory() as directory:
    work = Path(directory)
    slices = []
    for arch in ("arm64", "x86_64"):
        obj = work / f"{arch}.o"
        run(
            [
                "xcrun",
                "clang",
                "-arch",
                arch,
                "-mmacosx-version-min=12.0",
                "-Oz",
                "-Werror",
                "-ffreestanding",
                "-fno-objc-convert-messages-to-runtime-calls",
                "-c",
                source / "event.m",
                "-o",
                obj,
            ],
            check=True,
        )
        image = work / arch
        run(["xcrun", "ld", "-r", "-arch", arch, "-o", image, obj], check=True)
        slices.append(image)
    run(
        ["xcrun", "lipo", "-create", *slices, "-output", source / "event.macho"],
        check=True,
    )
