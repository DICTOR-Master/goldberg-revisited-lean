# Goldberg's Space-Filling Pentahedra in Lean

A Lean 4 / Mathlib formalisation of **Theorem 1 and Corollary 3 of DICTO's paper #129**, *Goldberg's Space-Fillers
Revisited: Knowns and Unknowns. Part I: The Pentahedra* (Version 1, 6 December 2026,
DICTO DOI: [10.5281/zenodo.24885696](https://doi.org/10.5281/zenodo.24885696); all versions
[10.5281/zenodo.24885695](https://doi.org/10.5281/zenodo.24885695)).

**Known, new, and the question answered.** Michael Goldberg tabulated the known convex space-filling pentahedra in
Table II of *The space-filling pentahedra* (J. Combin. Theory A 13 (1972) 437–443; parts 1 and 2, 13 entries) and of
its sequel (J. Combin. Theory A 17 (1974) 375–378; part 3, 6 entries), each with a construction; most entries are
families with free parameters. Every construction used here is his. New: a machine-checked proof that **each of the
nineteen pieces fills space for every value of its parameters**, under a strict definition of filling space (compact
convex body with non-empty interior, countably many isometric copies, cover, pairwise disjoint interiors, locally
finite). Also proved: the trapezoid pyramid of the trapezo-rhombic dodecahedron (TRD) is congruent to Goldberg's 5-II-0
with rhombus angle 120°. We found no earlier machine-checked proof that Goldberg's pentahedra fill space (sources in the
paper, Section 7). Question answered: does every piece of Goldberg's Table II fill space as he says, for every member
of its family? Yes.

Author and maintainer: DICTO. The Lean code was written with an AI agent (Claude Code, Opus); see `formalization.yaml`,
section `automation`.

## The result

```lean
def IsConvexBody (P : Set Space) : Prop :=
  IsCompact P ∧ Convex ℝ P ∧ (interior P).Nonempty

def IsTiling {ι : Type} (P : Set Space) (g : ι → Space ≃ᵃⁱ[ℝ] Space) : Prop :=
  IsConvexBody P ∧ Countable ι ∧ (⋃ i, g i '' P) = univ ∧
    (Pairwise fun i j => Disjoint (interior (g i '' P)) (interior (g j '' P))) ∧
    ∀ B : Set Space, Bornology.IsBounded B → {i | (g i '' P ∩ B).Nonempty}.Finite

def FillsSpace (P : Set Space) : Prop :=
  ∃ (ι : Type) (g : ι → Space ≃ᵃⁱ[ℝ] Space), IsTiling P g
```

`Space` is `EuclideanSpace ℝ (Fin 3)`. Each piece is defined in `Challenge.lean` as the convex hull of its corners, in
Goldberg's free parameters; for example

```lean
theorem goldberg5II0_fillsSpace (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    FillsSpace (goldberg5II0 p q s)
theorem goldberg5XI_fillsSpace (a l : ℝ) (ha : 0 < a) (hl0 : 0 < l) (hl1 : l < 1) :
    FillsSpace (goldberg5XI a l)
```

28 compared theorems: one `FillsSpace` statement for each of the nineteen entries (every member of each family), the
explicit lattice tilings of 5-II-0, 5-III and 5-IV, the cube's centre pyramid (`cubePyramid_fillsSpace`,
`cubePyramid_tiles_Z3`, and `goldberg5III_one_zero`: it is the member `r, s = 1, 0` of 5-III), the 5-II-0 member with
rhombus angle 120°, and the TRD trapezoid pyramid (`trdTrapezoidPyramid_congruent`, `trdTrapezoidPyramid_fillsSpace`).

## Correspondence with the paper

| #129 | Lean (`Challenge.lean`, namespace `GoldbergRevisited`) | Parameters and range |
|---|---|---|
| Theorem 1, 5-I | `goldberg5I_fillsSpace` | triangle `0, (b₁,0,0), (c₁,c₂,0)`, lateral edge `(d₁,d₂,d₃)`; `b₁, c₂, d₃ ≠ 0` |
| Theorem 1, 5-II-1 | `goldberg5II1_fillsSpace` | `p, q, s > 0`, `s p < h₀` |
| Theorem 1, 5-II-0 | `goldberg5II0_fillsSpace`, `goldberg5II0_tiles_lattice` | `p, q, s > 0` |
| Theorem 1, 5-III | `goldberg5III_fillsSpace`, `goldberg5III_tiles_lattice` | trigonal rhombohedron, edges `(r, s, s)`, `(s, r, s)`, `(s, s, r)`; `r ≠ s`, `r + 2s ≠ 0` |
| Theorem 1, 5-IV | `goldberg5IV_fillsSpace`, `goldberg5IV_tiles_lattice` | as 5-III |
| Theorem 1, 5-V, 5-VI-0, 5-VII | `goldberg5V_fillsSpace`, `goldberg5VI0_fillsSpace`, `goldberg5VII_fillsSpace` | none |
| Theorem 1, 5-VI-1 | `goldberg5VI1_fillsSpace` | `0 < k < 1` (Goldberg's `a = k/2`) |
| Theorem 1, 5-VIII-1, 5-VIII-0 | `goldberg5VIII1_fillsSpace`, `goldberg5VIII0_fillsSpace` | `h, c > 0` (`c = cot θ`), `W > 3hc` |
| Theorem 1, 5-IX | `goldberg5IX_fillsSpace` | `0 < a < 2` |
| Theorem 1, 5-X | `goldberg5X_fillsSpace` | `0 < t < 1` |
| Theorem 1, 5-XI | `goldberg5XI_fillsSpace` | `a > 0`, `0 < λ < 1` |
| Theorem 1, 5-XII | `goldberg5XII_fillsSpace` | `a, h > 0` |
| Theorem 1, 5-XIII-1, 5-XIII-0 | `goldberg5XIII1_fillsSpace`, `goldberg5XIII0_fillsSpace` | `a, h > 0`, `0 < k < h` |
| Theorem 1, 5-XIV-1, 5-XIV-0 | `goldberg5XIV1_fillsSpace`, `goldberg5XIV0_fillsSpace` | `p, q, f > 0` |
| Section 3, the cube's centre pyramid (5-III at `r, s = 1, 0`) | `cubePyramid_fillsSpace`, `cubePyramid_tiles_Z3`, `goldberg5III_one_zero` | |
| Corollary 3, the TRD trapezoid pyramid | `goldberg5II0_rhombus120_fillsSpace`, `trdTrapezoidPyramid_congruent`, `trdTrapezoidPyramid_fillsSpace` | |

Not stated in Lean (paper, Section 5): that directly congruent copies suffice (`FillsSpace` allows reflections; the
paper proves direct-copy tilings for one member of each family by exact certificates, Proposition 4); Goldberg's counts
`n` and `p`; the Dehn invariants; the corrections of the table (Theorem 2), which rest on exact computation outside
Lean. Each family is taken up to similarity; the ranges are Goldberg's open ranges, and nothing is stated at their ends
(`formalization.yaml`, `fidelity`, lists the convex hull at each closed end: lower-dimensional, another entry, a
tetrahedron, or a pentahedron not identified with another entry).

5-III and 5-IV are stated for the rhombohedra with edges `(r, s, s)`, `(s, r, s)`, `(s, s, r)`: equal edge lengths and
equal pairwise dot products `2rs + s²`, so threefold symmetry about the body diagonal `x = y = z` (trigonal
rhombohedra; every trigonal rhombohedron is similar to one of these). For 5-III and 5-IV the Lean theorems state the existence of periodic tilings with six and three copies per
period and the lattice of the rhombohedron's edges (placements existential); the dissections into six face pyramids
from the centre and three pyramids from a 3-fold vertex are geometric constructions, not part of the statements.

## Proof account

The proofs are in the library `GoldbergRevisited`:

* `Statement` holds every definition of `Challenge.lean`, its whole definitions block copied verbatim (Lean names
  auxiliary proof constants inside definitions after the first definition of the file that needs one, so the same text
  split over several modules gives different constants, which the comparator rejects); `scripts/compare_statements.py`
  checks this.
* `Basic`, `Volume`, `Cert`, `Tiling`: rational vectors and motions, separation of convex hulls, lower bounds for
  tetrahedron volumes, and the certificate `Cert` with its Boolean check (`decide +kernel`) and the theorem
  `Cert.tiles`: a passed check gives `IsTiling`. Disjoint interiors come from the separating planes; covering from the
  standard volume argument of tiling theory: the union of the copies is closed and lattice-invariant and has full volume
  over a fundamental domain, so its complement is an open null set, hence empty (the same argument as `GET.PB_cover` in
  DICTO's Grünbaum k = 10 entry, paper #115).
* `Transfer`: tilings carried by linear equivalences that commute with the linear parts of the motions
  (`Cert.tiles_conj`): conjugation keeps those orthogonal linear parts and carries the translation vectors, lattice
  shifts included, through the linear map, so one checked rational member of 5-II-0, 5-III and 5-IV gives every
  member (`FamilyII`, `FamilyIII`, `FamilyIV`).
* `Penta5V`, `Penta5VI0`, `Penta5VII`: single rational certificates on the honeycomb of Sommerville's tetrahedron
  No. 1 (12, 24, 24 copies per period), generated by `scripts/gen_certs.py` from the study data.
* `TruncPrism`, `Split`, `PentaPrisms`, `PentaCuts`, `PentaColumns`: truncated triangular prisms `tp O d u v` and
  Goldberg's cuts as statements about heights, for all parameters at once (`tp_slice`, `tp_disjoint`, `image_tp`,
  `tp_prism_fillsSpace`); the split lemma `fillsSpace_of_split` (a space-filler cut into congruent parts gives a tiling by one
  part) and the clipping lemma `clip_subset` (for 5-XI); the 120° screw columns of 5-XII and 5-XIV.
* `CubePyramid`, `FamilyTRD`: the cube's centre pyramid; the TRD pyramid by an explicit isometry (rotation by 150°
  about the axis and a translation).
* `FamilyControls`, `PentaControls`: negative controls proved inside the library (perturbed certificates evaluate to
  `false`; `split_dup_not_tiling`, `clip_needs_crossings`, `tp_slice_needs_order`, `quarterTurn_conj_not_isometry`,
  `flatSquare_not_fillsSpace`).

`Solution.lean` restates each theorem of `Challenge.lean` word for word and proves it from the library.

## Why it is of interest

* **A classical table, machine-checked in full.** Goldberg's papers of 1972–1982 tabulate the convex space-fillers with
  few faces known to him. Part I proves every entry of his pentahedra table for every
  member of its family, not for sample values: one rational member is checked exactly, and general lemmas (conjugation,
  truncated prisms, splitting into halves, clipping) carry it to the whole family.
* **A reusable method.** Certificates, conjugation by linear maps commuting with the linear parts of the motions,
  truncated prisms and the split and clipping
  lemmas, each with a negative control, apply to other space-fillers.
* **The table checked against it.** The same exact rebuild found 25 of Goldberg's 334 printed cells in disagreement with
  his constructions (22 misprints with clear print, 3 not certain in the copy used); the paper gives the computed values.

## Literature and sources checked

As listed in the paper (Section 7): Goldberg 1972 and 1974 (read in full), Goldberg 1974 on three tetrahedral families,
Federico 1975 (Table I); Grünbaum and Shephard 1980, the Handbook chapter on tilings (Harriss, Schattschneider and
Senechal 2017) and Schulte's survey (read in part); web searches of 6 December 2026 on formal proofs of space-filling
polyhedra (Lean, Coq, Isabelle) and on corrections of Goldberg's table. We found no earlier formalisation of these
statements and no published correction of the table in the sources checked.

## Files

- `Challenge.lean`: the statement surface (definitions and statements, every proof `sorry`), 28 compared theorems; read
  this first.
- `Solution.lean`: the same definitions and statements with proofs.
- `GoldbergRevisited/`: the proof library (see the proof account).
- `comparator.json`: the 28 compared theorems and the permitted axioms.
- `formalization.yaml`: metadata (v0.4).
- `scripts/`: `check-lean-sources.py`, `verify-comparator.sh` (Palomar template), `compare_statements.py` (the one
  definitions block), `gen_certs.py` (certificate generator; reads the study data).

## Build and check

```text
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
./scripts/verify-comparator.sh
```

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`. `scripts/verify-comparator.sh` runs the toolchain's
`lake comparator` with Lean's kernel and the independent kernels NanoDa and con-ron. Axioms: `propext`,
`Classical.choice`, `Quot.sound` only; no `sorry` outside `Challenge.lean`, no `native_decide`; the certificates are
kernel evaluations (`decide +kernel`). The heaviest modules (`Penta5VII`, `Penta5VI0`) need about 13 GB of memory to
build; build them one at a time on smaller machines.

Controls. Changed claims are rejected: a corner moved (the separation check fails), a lattice twice too wide (the volume
check fails), the split lemma with two equal "halves", the clipping lemma without the crossing points, the slicing lemma
with heights out of order, and the 5-IX proof at `a = 3`, outside its range. A copy of the entry with one hypothesis of
the 5-IX statement changed from `a < 2` to `a < 3` is rejected by the comparator ("theorem statement do not match").

Submission, when the author decides: <https://submit.palomar-registry.org/>.

### About the GitHub workflow

The library and its documentation build in the GitHub workflow, but the free hosted runner does not have the memory for
the full three-kernel comparator on this library (the run is stopped while one kernel replays the solution). The
comparator passes in full on a larger machine (all three kernels accept; altered statements are rejected), and the entry
was checked and registered by Palomar (PALOMAR-2026-12-06-000062).

## Authorship

DICTO: the project of revisiting Goldberg's space-filler papers and its title; the strict definition of filling space
used in the statements; the decision to prove every family for every member. The constructions are Goldberg's.
Computation, proofs, the Lean statements and proofs, and drafting were done with Claude (Anthropic); see
`formalization.yaml`, section `automation`. The paper has not had human peer review; no independent human line-by-line
audit of the Lean code has been made.

## Licence

Apache-2.0 (`LICENSE`). The paper is CC BY-SA 4.0.
