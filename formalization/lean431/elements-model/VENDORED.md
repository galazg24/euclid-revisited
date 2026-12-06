# `vendor-plane/` — a frozen snapshot of track 1's ℂ-plane model

**Vendored from:** this repository, commit `5bbcab7949a463e84dca42579c475a8ce4a1a732`
**Vendored on:** 2026-08-04
**Files:** 13 `.lean` files, 3 794 lines, copied verbatim
**Proof edits:** none.  Each file differs from its source by an 18-line provenance header
and by nothing else — checkable with `cmp` (see *Verifying* below).

---

## Why

`elements-model` used to carry

```toml
[[require]]
name = "model"
path = "../model"
```

`ElementsModel/Plane.lean` imports `EuclidModel.{Basic, Neutral, Ordered, Congruence,
EuclidInstance, Continuity}` and `ElementsModel/Area.lean` imports `EuclidModel.Area`;
those in turn import `Euclid.{Axioms, Area}` from track 1's zero-dependency package.  So
track 2's model could not build without track 1 present at a fixed relative path — a
standalone copy, or the split-off publication repository of `docs/PLAN-REORG.md` §8, would
contain a model package that does not build.

`docs/PLAN-REORG.md` §3.4 prices four ways out and selects **(iii) vendor a frozen
snapshot**: copy the exact closure in, drop the require, change no proof.  This directory
is that snapshot.

What it buys, beyond a buildable standalone copy: **no track-1 change can reach a track-2
file by any path.**  §3.4 records two defects that arrived through the old require, neither
of which was being looked for at the time.

What it costs: **permanent divergence.**  These files no longer track `model/` and `lean/`.
That is the deliberate trade, not an oversight.

---

## The closure, and how it was derived

Roots — everything `ElementsModel/*.lean` imports from outside its own package, other than
`Elements.Axioms` (which comes from `../elements`, a require that stays) and Mathlib:

```
ElementsModel/Plane.lean : EuclidModel.{Basic, Neutral, Ordered, Congruence,
                                       EuclidInstance, Continuity}
ElementsModel/Area.lean  : EuclidModel.Area
```

Closed under `^import` transitively (`grep -rn '^import' model/EuclidModel/*.lean
lean/Euclid/*.lean`), discarding Mathlib imports:

| module | imports (non-Mathlib) |
|---|---|
| `EuclidModel.Basic` | — |
| `EuclidModel.Angle` | `EuclidModel.Basic` |
| `EuclidModel.Neutral` | `EuclidModel.Basic`, **`Euclid.Axioms`** |
| `EuclidModel.Ordered` | `EuclidModel.Neutral`, `EuclidModel.Angle` |
| `EuclidModel.Congruence` | `EuclidModel.Ordered` |
| `EuclidModel.EuclidInstance` | `EuclidModel.Congruence` |
| `EuclidModel.Continuity` | `EuclidModel.EuclidInstance` |
| `EuclidModel.Area` | `EuclidModel.Continuity`, **`Euclid.Area`** |
| `Euclid.Prelude` | — |
| `Euclid.Axioms` | `Euclid.Prelude` |
| `Euclid.Basic` | `Euclid.Axioms` |
| `Euclid.Order` | `Euclid.Basic` |
| `Euclid.Area` | `Euclid.Order` |

`EuclidModel.Angle` enters transitively via `EuclidModel.Ordered`, not directly.

**The 13 vendored modules**

```
vendor-plane/EuclidModel/  Basic  Neutral  Angle  Ordered  Congruence
                           EuclidInstance  Continuity  Area          (8 files, 1 857 lines)
vendor-plane/Euclid/       Prelude  Axioms  Basic  Order  Area        (5 files, 1 937 lines)
```

**What is deliberately NOT vendored, and why it is not reachable**

| not vendored | why |
|---|---|
| `model/EuclidModel.lean` (the root aggregator) | nothing imports it; it pulls in `Producers` |
| `model/EuclidModel/Producers.lean` | imported only by that root aggregator |
| `lean/Euclid.lean` (root aggregator) | nothing here imports it |
| `lean/Euclid/{Triangles, Angles, Pythagoras, Model}.lean` | reachable only through `Euclid.Pythagoras`, i.e. only through `EuclidModel.Producers` |
| `lean/tools/` | not part of any build |

Both root aggregators are omitted on purpose, which is why `elements-model/lakefile.toml`
gives each vendored `[[lean_lib]]` an explicit `roots` list instead of a glob: the closure
is stated in the build file, and a module drifting into or out of it becomes a build error
rather than a silent widening.

---

## Layout and module names

`vendor-plane/` is the `srcDir` of two extra libraries declared in
`elements-model/lakefile.toml`, so the module names are unchanged — `EuclidModel.Basic` is
still `EuclidModel.Basic`, `Euclid.Axioms` is still `Euclid.Axioms`.  **No `import` line in
`ElementsModel/*.lean` was touched**, and none needs to be.

---

## Re-vendoring

Do not patch a file under `vendor-plane/`.  To pick up an upstream change:

1. Recompute the closure — the roots are the non-Mathlib, non-`Elements.*` imports of
   `ElementsModel/*.lean`, closed under `^import`:

   ```
   grep -rn '^import' ElementsModel.lean ElementsModel/*.lean
   grep -rn '^import' ../model/EuclidModel/*.lean ../lean/Euclid/*.lean
   ```

   If the module list changed, update the `roots` arrays in `lakefile.toml` and the tables
   above in the same commit.

2. Recopy the files wholesale, regenerating the header with the *current* commit and date:

   ```sh
   cd <repo root>
   COMMIT=$(git rev-parse HEAD); DATE=$(date +%F)
   # for each module M and its source path SRC:
   #   emit the 18-line header naming SRC, COMMIT, DATE, then `cat SRC`
   ```

3. Re-check that every body is byte-identical to its source, and rebuild.

**Verifying** (the header is exactly lines 1–18, so the body starts at line 19):

```sh
cd <repo root>
for m in Basic Neutral Angle Ordered Congruence EuclidInstance Continuity Area; do
  cmp <(tail -n +19 elements-model/vendor-plane/EuclidModel/$m.lean) model/EuclidModel/$m.lean
done
for m in Prelude Axioms Basic Order Area; do
  cmp <(tail -n +19 elements-model/vendor-plane/Euclid/$m.lean) lean/Euclid/$m.lean
done
```

Silence means the snapshot is a verbatim copy of the current sources.  Output means either
an upstream change is pending re-vendoring, or somebody edited a vendored file in place —
which is what this document exists to forbid.

---

## What this does not change

* `elements/` and `lean/` remain zero-dependency packages; both `lake-manifest.json` files
  still read `"packages": []`.  Nothing here touches either.
* `model/` still requires `../lean`.  Vendoring severs the *track-2* dependency on track 1,
  not track 1's own internal one.
* No proof, statement, definition or axiom anywhere was changed, added or removed.
