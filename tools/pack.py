"""Make a deterministic source-only archive, with no local owner metadata."""
from gzip import GzipFile
from io import BytesIO
from pathlib import Path
from tarfile import TarInfo, open as taropen

source = Path("paper/main.tex").read_bytes()
entry = TarInfo("main.tex")
entry.size = len(source)
entry.mode = 0o644
with Path("build/arxiv.tar.gz").open("wb") as stream:
    with GzipFile(filename="", mode="wb", fileobj=stream, mtime=0) as zipped:
        with taropen(mode="w", fileobj=zipped, name=None) as archive:
            archive.addfile(entry, BytesIO(source))
with taropen("build/arxiv.tar.gz") as archive:
    if archive.getnames() != ["main.tex"] or archive.extractfile("main.tex").read() != source:
        raise SystemExit("Source round trip failed")
print("Verified build/arxiv.tar.gz")
