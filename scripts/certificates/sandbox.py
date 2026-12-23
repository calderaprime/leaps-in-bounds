"""Run code from a submission in a sandbox: a generator, or the build of a
Lean proof, which runs whatever the proof's `#eval`s and tactics do.

The sandbox has no network, and can write only to the directories it's given.
On Linux (bubblewrap) it also can't see any files but the system's and those
it's given, which matters on a CI runner, whose other files and sockets could
be used to interfere with the rest of the job. On macOS (sandbox-exec) it can
read the user's files, but has no way to send them anywhere, except by
printing them.
"""

import pathlib
import shutil
import sys
from typing import Iterable

from .errors import CertificateError


MACOS_PROFILE = """\
(version 1)
(allow default)
(deny network*)
(deny file-write*)
(allow file-write* {writable} (literal "/dev/null"))
"""

# What programs need from the system. /run and /var are left out: they hold
# sockets, such as Docker's, that would be a way out of the sandbox.
LINUX_SYSTEM = ["/usr", "/bin", "/sbin", "/lib", "/lib32", "/lib64", "/etc"]


def sandbox_command(
    command: list[str],
    cwd: pathlib.Path,
    writable: Iterable[pathlib.Path],
    readable: Iterable[pathlib.Path] = (),
) -> list[str]:
    """Wrap a command to run in a sandbox. `writable` directories can be read
    too. All paths must be resolved, and `writable` can be inside `readable`."""
    writable = list(writable)
    if sys.platform == "darwin" and shutil.which("sandbox-exec"):
        rules = " ".join(f'(subpath "{path}")' for path in writable)
        return ["sandbox-exec", "-p", MACOS_PROFILE.format(writable=rules), *command]
    if sys.platform.startswith("linux") and shutil.which("bwrap"):
        args = ["bwrap", "--unshare-all", "--die-with-parent", "--new-session"]
        for path in LINUX_SYSTEM:
            args += ["--ro-bind-try", path, path]
        args += ["--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp"]
        for path in readable:
            args += ["--ro-bind", str(path), str(path)]
        for path in writable:
            args += ["--bind", str(path), str(path)]
        return [*args, "--chdir", str(cwd), *command]
    raise CertificateError(
        "Running code from a submission needs a sandbox: sandbox-exec on macOS, or bubblewrap (bwrap) on Linux"
    )
