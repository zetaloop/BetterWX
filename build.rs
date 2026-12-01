fn main() -> std::io::Result<()> {
    println!("cargo::rerun-if-changed=logo.ico");
    if std::env::var("CARGO_CFG_TARGET_OS").unwrap() == "windows" {
        let status = std::process::Command::new("powershell.exe")
            .args([
                "-NoProfile",
                "-NonInteractive",
                "-Command",
                r#"
$ErrorActionPreference = 'Stop'
$package = Join-Path $env:OUT_DIR 'foundation.nupkg'
$dll = Join-Path $env:OUT_DIR 'Microsoft.WindowsAppRuntime.Bootstrap.dll'
Invoke-WebRequest -UseBasicParsing 'https://www.nuget.org/api/v2/package/Microsoft.WindowsAppSDK.Foundation' -OutFile $package
Add-Type -AssemblyName System.IO.Compression.FileSystem
$archive = [IO.Compression.ZipFile]::OpenRead($package)
try {
    $entry = $archive.GetEntry('runtimes/win-x64/native/Microsoft.WindowsAppRuntime.Bootstrap.dll')
    [IO.Compression.ZipFileExtensions]::ExtractToFile($entry, $dll, $true)
} finally {
    $archive.Dispose()
}
$info = [Diagnostics.FileVersionInfo]::GetVersionInfo($dll)
$version = $info.FileMajorPart, $info.FileMinorPart, $info.FileBuildPart, $info.FilePrivatePart -join ', '
[IO.File]::WriteAllText((Join-Path $env:OUT_DIR 'bootstrap.rs'), "const VERSION: [u16; 4] = [$version];")
"#,
            ])
            .status()?;
        if !status.success() {
            return Err(std::io::Error::other(
                "Windows App Runtime bootstrap download failed",
            ));
        }
        winresource::WindowsResource::new()
            .set_icon("logo.ico")
            .compile()?;
    }
    Ok(())
}
