"""Package the limit-two proof draft with reproducible paths and integrity hashes.

This checks file completeness and archive integrity, not mathematical correctness.
Run after rebuilding PL/limit-two-preprint-PL.pdf or updating the supplements.
"""

from __future__ import annotations

import hashlib
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parent
ARCHIVE = ROOT / "limit-two-preprint-and-supplements.zip"
REQUIRED = [
    "README.md",
    "PL/main.tex",
    "PL/deficit-toda-PL.tex",
    "PL/deficit-toda-PL.pdf",
    "PL/rate-PL.tex",
    "PL/rate-PL.pdf",
    "PL/limit-two-preprint-PL.pdf",
    "supplements/README.md",
    "supplements/research_source_0.txt",
    "supplements/preprint_v7_main_source.tex",
    "supplements/asymptotics_single_term.md",
    "supplements/Granica_2_dalsza_proba_2026-12-01.tex",
    "supplements/firstmode_column_shape_2026-12-01.md",
    "supplements/firstmode_toda_curvature_2026-12-01.md",
    "supplements/audit_critical_comparison_transfer_2026-12-01.md",
    "supplements/structured_first_column_2026-12-01.md",
    "supplements/higher_schur_bridge_2026-12-01.md",
    "supplements/perturbed_mellin_zero_count_2026-12-01.md",
    "supplements/low_theta_transformed_modes_2026-12-01.md",
    "checks/verify_limit2_algebra.py",
    "checks/verification_limit2_algebra.json",
    "checks/requirements.txt",
    "package.py",
]


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def main() -> None:
    for relative in REQUIRED:
        if not (ROOT / relative).is_file():
            raise FileNotFoundError(f"Required package file is missing: {relative}")

    payload_names = set(REQUIRED)
    payload_names.update(
        path.relative_to(ROOT).as_posix()
        for path in (ROOT / "supplements").iterdir()
        if path.is_file() and path.suffix in {".md", ".txt", ".tex"}
    )
    payload = {name: (ROOT / name).read_bytes() for name in sorted(payload_names)}
    manifest = "".join(f"{sha256(data)}  {name}\n" for name, data in payload.items())
    archive_payload = dict(payload)
    archive_payload["SHA256SUMS"] = manifest.encode("utf-8")

    with ZipFile(ARCHIVE, "w", compression=ZIP_DEFLATED, compresslevel=9) as archive:
        for name, data in sorted(archive_payload.items()):
            entry = ZipInfo("limit-two/" + name, date_time=(2026, 12, 1, 0, 0, 0))
            entry.compress_type = ZIP_DEFLATED
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, data, compress_type=ZIP_DEFLATED, compresslevel=9)

    with ZipFile(ARCHIVE) as archive:
        failed = archive.testzip()
        if failed:
            raise RuntimeError(f"Archive CRC validation failed: {failed}")
        for name, data in archive_payload.items():
            if archive.read("limit-two/" + name) != data:
                raise RuntimeError(f"Archive content mismatch: {name}")

    outer_manifest = manifest + f"{sha256(ARCHIVE.read_bytes())}  {ARCHIVE.name}\n"
    (ROOT / "SHA256SUMS").write_text(outer_manifest, encoding="utf-8")
    print(f"Packaged {len(payload)} payload files: {ARCHIVE.name}")
    print(f"SHA256 {sha256(ARCHIVE.read_bytes())}")


if __name__ == "__main__":
    main()
