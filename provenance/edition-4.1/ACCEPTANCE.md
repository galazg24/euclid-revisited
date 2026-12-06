# Edition 4.1 acceptance and signature

Fernando Galaz-García and Fabian Januszewski accepted Edition 4.1 of Books I and II. Fernando recorded his acceptance and approved the final title-page correction. Fabian reviewed the corrected volumes and certified them with his historical Ed25519 signing key. His annotated Git tag authenticates the edition manifest, PDF hashes and page counts. Fernando’s acceptance is documentary.

| Scholarly edition identity | Value |
|---|---|
| Annotated tag | `edition-books-i-ii-4.1-release` |
| Signed tag object | `64bfa04bc52a8d81bb3de67ea2c7e706ec6f4917` |
| Edition commit | `583dd392ee838b1abb78a95c514b7d0b29033e5e` |
| Edition tree | `5eed27f7567b72d0057b2d19d61e42ba06592b91` |
| Signing-key fingerprint | `SHA256:zzQ5Y3L1r1cDupzYsFNB30dMrxxl8lc1NokYWf0RYhQ` |
| SHA-256 of the edition manifest | `02a9d6cdf1448a9d996937d122c2756f81d47d10efc2b89d2236ddc9542c4a5d` |

| Signed volume | Pages | SHA-256 |
|---|---:|---|
| [Book I](../../books/pdf/edition-4.1/book-i.pdf) | 301 | `fefdd68cb17d405ef708782925e837a311a6ebe3a72454f53ce552de50c50993` |
| [Book II](../../books/pdf/edition-4.1/book-ii.pdf) | 68 | `804b2b6ed9b54ca430086cf6dde081a88ce755d6ad7a0056f1364257451bbcd7` |
| [Combined Books I and II](../../books/pdf/edition-4.1/elements-i-ii.pdf) | 371 | `41d1e010aeb78c491dd4c181d7d54a955c07d8dbce0f6a85a90c145c68caf57f` |

An independent fresh clone verified the SSH signature in the Git namespace against the public key enrolled before Edition 4.1. The enrolment file has Git blob identity `547480d93ee6014ad3cd15b51dabad7ed6a063cb` in the historical record at `47aafc494da165621ec4a6a9d995e6d747f33d40`. The tag message matched the previously recorded copy byte-for-byte. The signed target, its tree, both manifests and all three PDF hashes and page counts verified.

Edition 4.1 adds the Fitzpatrick acknowledgement, the scoped licence and updated edition identification to the title pages of Edition 4.0. The final correction changed the acknowledgement’s apostrophe. Fabian independently confirmed the correspondence of all 737 post-title pages with Edition 4.0. Two isolated TeX Live 2019 builds reproduced the corrected PDFs. The 328 Lean files retain their accepted bytes. The private historical archive preserves the signed predecessor. Edition 4.1 is the sole back-translation in this distribution. [Editorial comparison and reproduction](FINAL_TITLE_PAGES.md)

## Verify the scholarly tag

From a clone containing the edition tag, use Git with SSH signing support and OpenSSH. Check the trusted public-key fingerprint above against the independently enrolled key. The following commands verify the tag, its target, the archived copy of its payload and the edition files.

```sh
set -eu
tag=edition-books-i-ii-4.1-release
commit=583dd392ee838b1abb78a95c514b7d0b29033e5e
signers=provenance/signature/allowed-signers
test "$(git hash-object "$signers")" = 547480d93ee6014ad3cd15b51dabad7ed6a063cb
test "$(git rev-parse "refs/tags/$tag")" = 64bfa04bc52a8d81bb3de67ea2c7e706ec6f4917
git -c gpg.format=ssh -c gpg.ssh.allowedSignersFile="$PWD/$signers" verify-tag "$tag"
test "$(git rev-parse "$tag^{commit}")" = "$commit"
test "$(git rev-parse "$tag^{tree}")" = 5eed27f7567b72d0057b2d19d61e42ba06592b91
git cat-file tag "$tag" | cmp - provenance/edition-4.1/edition.tag
printf '%s  %s\n' 02a9d6cdf1448a9d996937d122c2756f81d47d10efc2b89d2236ddc9542c4a5d provenance/edition-4.1/SHA256SUMS | sha256sum -c -
sha256sum -c provenance/edition-4.1/SHA256SUMS
```

The [signed tag payload](edition.tag) travels with the repository snapshot for archival verification. The publication documentation is a later commit. The scholarly tag continues to identify the original edition commit. The repository version `v1.0.0` identifies the research distribution.
