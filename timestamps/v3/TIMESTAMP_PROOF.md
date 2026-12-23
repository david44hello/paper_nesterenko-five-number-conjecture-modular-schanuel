# Cryptographic Timestamp Proof — paper_nesterenko-five-number-conjecture-modular-schanuel (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_nesterenko-five-number-conjecture-modular-schanuel (v3)`
- **Proof Package Generated:** `2026-12-23 09:10:15 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `810e35f2820a236738581859f45ff8f0cdc673675e5a78feeed3d8a9ebf46599`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 09:10:13 UTC** (signed by DigiCert, serial `0x35EE97027B5DFB43E40162210F46B5ED`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 09:10 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `nesterenko_five_number_conjecture_v3_frozen.pdf` | 715,191 | `7669bf627907a417de4fab8d8d7766606274c6da5c5ab30b35d1aeee729258cb` |
| `nesterenko_five_number_conjecture_v3.tex` | 109,870 | `91076b8b077e989b1d94e6ef2d8d9c49c57e3d8622ba5098d59490a7983b0c89` |
| `nesterenko_five_number_conjecture_v3_source.zip` | 32,574 | `1cd21299fd5fc1cdc609e99369f2359cbd78d04791f61a015136bbf155a82f51` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `810e35f2820a236738581859f45ff8f0cdc673675e5a78feeed3d8a9ebf46599`) at **`2026-12-23 09:10:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `nesterenko_five_number_conjecture_v3_frozen.pdf.tsr` certifies `nesterenko_five_number_conjecture_v3_frozen.pdf` (SHA-256 `7669bf627907a417de4fab8d8d7766606274c6da5c5ab30b35d1aeee729258cb`) at **`2026-12-23 09:10:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `810e35f2820a236738581859f45ff8f0cdc673675e5a78feeed3d8a9ebf46599`) — **Pending Bitcoin confirmation — submitted 2026-12-23 09:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `nesterenko_five_number_conjecture_v3_frozen.pdf.ots` certifies `nesterenko_five_number_conjecture_v3_frozen.pdf` (SHA-256 `7669bf627907a417de4fab8d8d7766606274c6da5c5ab30b35d1aeee729258cb`) — **Pending Bitcoin confirmation — submitted 2026-12-23 09:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25558619
- **GitHub:** https://github.com/david44hello/paper_nesterenko-five-number-conjecture-modular-schanuel/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25558619`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_nesterenko-five-number-conjecture-modular-schanuel/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_nesterenko-five-number-conjecture-modular-schanuel`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_nesterenko-five-number-conjecture-modular-schanuel (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `nesterenko_five_number_conjecture_v3_frozen.pdf` and `nesterenko_five_number_conjecture_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
