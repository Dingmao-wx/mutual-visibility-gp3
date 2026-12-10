"""Build the pinned CakeML x64 checker with a Windows host adapter."""
import argparse
import hashlib
from pathlib import Path
import subprocess


INPUTS = {
    "cake_lpr.S": "d20ceae0d8fe973a03a1ba8db623b2594161721ab9091305ae60cd581dcc78f7",
    "basis_ffi.c": "bd498883fdc0577d734a771fe8197c5ff571f2abdd769b8dc95d46818db5cbbc",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    parser.add_argument("output_dir", type=Path)
    parser.add_argument("--gcc", default="gcc")
    args = parser.parse_args()
    sources = {}
    for name, digest in INPUTS.items():
        raw = (args.upstream / name).read_bytes()
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError(f"Unexpected upstream SHA-256 for {name}")
        sources[name] = raw.decode("ascii")
    out = args.output_dir.resolve()
    out.mkdir(parents=True, exist_ok=True)

    # The x64 code body is unchanged. Its FFI and entry point use the
    # SysV register convention, which MinGW can provide directly.
    asm = sources["cake_lpr.S"].replace("# define wcdecl(s) windows_##s", "# define wcdecl(s) s")
    c = sources["basis_ffi.c"].replace("#include <sys/mman.h>", "#include <windows.h>")
    c = c.replace("extern void cml_main", "extern __attribute__((sysv_abi)) void cml_main")
    c = c.replace("void cml_exit(", "__attribute__((sysv_abi)) void cml_exit(")
    c = c.replace("void *cml_install(", "__attribute__((sysv_abi)) void *cml_install(")
    for name in ("get_arg_count", "get_arg_length", "get_arg", "open_in", "open_out", "read", "write", "close"):
        c = c.replace(f"void ffi{name} ", f"__attribute__((sysv_abi)) void ffi{name} ")
    c = c.replace("O_RDONLY);", "O_RDONLY|O_BINARY);")
    c = c.replace("O_RDWR|O_CREAT|O_TRUNC, S_IRUSR|S_IWUSR|S_IRGRP|S_IROTH",
                  "O_RDWR|O_CREAT|O_TRUNC|O_BINARY, _S_IREAD|_S_IWRITE")
    c = c.replace("aligned_alloc(1024 * 1024, heap_size + stack_size)",
                  "VirtualAlloc(NULL, heap_size + stack_size, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE)")
    (out / "checker.S").write_text(asm, encoding="ascii", newline="\n")
    (out / "host.c").write_text(c, encoding="ascii", newline="\n")
    subprocess.run([args.gcc, "-O2", "host.c", "checker.S", "-o", "cake_lpr.exe"], cwd=out, check=True)


if __name__ == "__main__":
    main()
