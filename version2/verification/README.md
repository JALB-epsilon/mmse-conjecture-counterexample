# Checks of the Lean files for the second version

Five proof checkers accepted the files in [`../lean`](../lean) on 2026-12-23. These files contain 188 declarations, of which 170 are theorems. The root `Journal.lean` only imports the others.

| Checker | Result | Record |
|---|---|---|
| Lean kernel, `leanchecker` | replayed the 17 modules | [leanchecker.txt](leanchecker.txt) |
| Lean4Lean | 188 declarations, 56,079 with their dependencies, starting from an empty environment | [lean4lean.txt](lean4lean.txt) |
| Nanoda | 58,109 declarations, with only three permitted axioms | [nanoda_bin.txt](nanoda_bin.txt) |
| con-ron | 56,079 declarations, `--verified` | [con-ron.txt](con-ron.txt) |
| con-leche | 56,079 declarations, `--verified` | [con-leche.txt](con-leche.txt) |

Nanoda, con-ron and con-leche read one export. It contains every declaration of the 16 modules with content and everything they depend on, in Mathlib and in the library of this repository. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. [coverage.json](coverage.json) lists the number of declarations in each module, the digest of the export and the digest of every source file. The counts differ because the checkers count inductive types and generated declarations in different ways. Con-ron and con-leche share a design. The checks of the library itself are recorded in [`verification/`](../../verification/README.md).

The three readers are the binaries distributed with Lean 4.37.1. Lean4Lean and the exporter are pinned to the same commits as for the library and were built with Lean 4.29.0-rc3.

## Reproduction

Run these commands from the root of the repository. `readers` is the `bin` directory of Lean 4.37.1.

```sh
work="$(mktemp -d)"; root="$PWD"
(cd version2/lean && lake exe cache get && lake build)
git clone https://github.com/digama0/lean4lean.git "$work/lean4lean"
git -C "$work/lean4lean" checkout --detach 9e068dc21e6bebb8642e00c91305d03794355c46
python3 verification/prepare_replay.py "$work/lean4lean"
(cd "$work/lean4lean" && lake build project_replay)
git clone https://github.com/leanprover/lean4export.git "$work/export"
git -C "$work/export" checkout --detach cb4cd708e90f35252735c662bc97b55980d780a4
mkdir "$work/driver"
cp "$work/export/Export.lean" version2/verification/JournalExport.lean version2/verification/lakefile.toml lean-toolchain "$work/driver"
(cd "$work/driver" && lake build journal_export)

cd version2/lean
modules="$(ls *.lean | sed 's/\.lean$//' | grep -v '^Journal$')"
lake env leanchecker -v Journal $modules
lake env "$work/lean4lean/.lake/build/bin/project_replay" Journal $modules
lake env "$work/driver/.lake/build/bin/journal_export" "$work/inventory.json" Journal $modules > "$work/all.ndjson"
"$readers/con-ron" --verified --jobs=3 "$work/all.ndjson"
"$readers/con-leche" --verified --jobs=3 "$work/all.ndjson"
```

Nanoda takes a configuration file with the path of the export and the three permitted axioms, as in [`verification/external.py`](../../verification/external.py).
