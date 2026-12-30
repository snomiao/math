"""Build reproducible TeX and TeX-with-code archives without owner metadata."""
from gzip import GzipFile
from io import BytesIO
from pathlib import Path
from tarfile import TarInfo, open as taropen
import re
import sys


def read(name):
    path = Path(name)
    if path.resolve() != Path.cwd()/name or not path.is_file():
        raise ValueError(f"Expected a regular source file at {name}")
    data = path.read_bytes()
    data.decode("utf-8")
    if b"\0" in data:
        raise ValueError(f"Binary content in {name}")
    return data


def code():
    """Follow the library imports and the explicit verification targets."""
    names = {
        "LICENSE", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
        "Audit.lean", "AuditAll.lean", "tools/check_audit.py", "tools/check_modules.py",
        "numerics/requirements.txt", "numerics/floor.cpp",
    }
    modules = {"Spectral"}
    while modules:
        module = modules.pop()
        name = module.replace(".", "/")+".lean"
        if name in names:
            continue
        names.add(name)
        imports = re.findall(r"^import (Spectral[.][A-Za-z0-9_]+)$",
                             read(name).decode(), re.M)
        modules.update(imports)
    makefile = read("Makefile").decode()
    names.update(re.findall(r"^\t\$\(PYTHON\) (numerics/[a-z0-9_]+\.py)$", makefile, re.M))
    if "numerics/floor.py" not in names or "Spectral/WeightFloor.lean" not in names:
        raise ValueError("Incomplete verification inputs")
    files = {"anc/"+name: read(name) for name in sorted(names)}
    # Leave typesetting at the archive root and provide the proof targets
    # in a separate build that works after unpacking the source.
    targets = makefile[makefile.index("proof:\n"):makefile.index("\npaper:\n")]
    files["anc/Makefile"] = (
        "PYTHON ?= .venv/bin/python\n"
        ".PHONY: check proof audit audit-all numerical floor-check\n"
        "check: audit audit-all numerical\n\n"+targets
    ).encode()
    files["anc/README.txt"] = read("tools/ancillary.txt")
    return files


def pack(name, files):
    with (Path("build")/name).open("wb") as stream:
        with GzipFile(filename="", mode="wb", fileobj=stream, mtime=0) as zipped:
            with taropen(mode="w", fileobj=zipped, name=None) as archive:
                for path, source in files.items():
                    entry = TarInfo(path)
                    entry.size = len(source)
                    entry.mode = 0o644
                    archive.addfile(entry, BytesIO(source))
    with taropen(Path("build")/name) as archive:
        if archive.getnames() != list(files):
            raise ValueError("Archive manifest mismatch")
        for member in archive:
            if (not member.isfile() or member.uid or member.gid or member.uname or
                    member.gname or member.mtime or member.mode != 0o644 or
                    archive.extractfile(member).read() != files[member.name]):
                raise ValueError(f"Archive round trip failed for {member.name}")
    print(f"Verified build/{name} ({len(files)} source files)")


def edge_article(master):
    """A shorter reading of the opposite-edge section of the same work."""
    text = master.decode("utf-8")
    begin = r"\section{Prescribing both edges at a fixed mean}\label{sec:opposite}"
    end = r"\section{Higher levels and coupled pairs}"
    if text.count(begin) != 1 or text.count(end) != 1:
        raise ValueError("Expected unique section boundaries")
    section = text.split(begin)[1].split(end)[0].strip()
    section = section[section.index(r"\subsection{"):]
    section = section.replace(r"\subsection{", r"\section{")
    refs = []
    for cite in ("cmz", "zz", "qz", "la", "llnp", "mpv", "fv"):
        key = r"\bibitem{" + cite + "}"
        item = text.split(key)[1].split(r"\bibitem{")[0]
        refs.append(key + item.rstrip())
    template = read("paper/edges.tex.in").decode("utf-8")
    article = template.replace("% INCLUDED BODY", section)
    article = article.replace("% INCLUDED REFERENCES", "\n".join(refs))
    return article.encode("utf-8")


if __name__ == "__main__":
    tex = {"main.tex": read("paper/main.tex")}
    edges = {"main.tex": edge_article(tex["main.tex"])}
    if sys.argv[1:] == ["--edges"]:
        Path("build/edges.tex").write_bytes(edges["main.tex"])
        sys.exit(0)
    if sys.argv[1:]:
        sys.exit("Usage: python tools/pack.py [--edges]")
    ancillary = code()
    pack("arxiv.tar.gz", tex)
    pack("arxiv-with-code.tar.gz", tex | ancillary)
    pack("edges.tar.gz", edges)
    pack("edges-with-code.tar.gz", edges | ancillary)
