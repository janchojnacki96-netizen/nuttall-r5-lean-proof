"""Split the proposed mass fixture. This is not a proof of containment."""
from hashlib import sha256
from pathlib import Path
import re
import sys

RAW_SHA = "23c0e701e1d17dd074b704a2ff5b45ebbc15d78fc125d548da59b2bf22b836ce"
PREFIX_SHA = "0eac390663fbc056d10a6012f5876b96d9e48699c5e048e43a7bf6c496ea898b"
COUNT, LIMIT, SIZE = 65556, 20742, 512

def main() -> None:
    if len(sys.argv) != 3:
        raise SystemExit("usage: split-masses.py RAW OUTPUT_DIRECTORY")
    raw = Path(sys.argv[1]).read_bytes()
    if sha256(raw).hexdigest() != RAW_SHA:
        raise SystemExit("rank-500 raw mass hash mismatch")
    header, *rows = raw.splitlines()
    if header != b"131072 65556 9000" or len(rows) != COUNT:
        raise SystemExit("rank-500 mass dimensions mismatch")
    if any(re.fullmatch(rb"[0-9a-f]+", row) is None for row in rows):
        raise SystemExit("rank-500 mass entry is not unsigned hexadecimal")
    if any(row != b"0" for row in rows[LIMIT:]):
        raise SystemExit("rank-500 proposed zero suffix is not zero")
    prefix = b"\n".join(rows[:LIMIT]) + b"\n"
    if sha256(prefix).hexdigest() != PREFIX_SHA:
        raise SystemExit("rank-500 sliced fixture hash mismatch")
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    for k, start in enumerate(range(0, LIMIT, SIZE)):
        data = b"\n".join(rows[start:min(start + SIZE, LIMIT)]) + b"\n"
        dest = out / f"{k:02d}.hex"
        tmp = dest.with_suffix(".hex.tmp")
        tmp.write_bytes(data)
        tmp.replace(dest)

if __name__ == "__main__":
    main()
