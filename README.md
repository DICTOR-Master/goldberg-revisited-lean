# Goldberg's Space-Filling Pentahedra in Lean

A Lean 4 / Mathlib formalisation of **Theorem 1, Proposition 4 and Corollary 3 of DICTO's paper #129**, *Goldberg's Space-Fillers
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
with rhombus angle 120°. Proposition 4 of the paper is proved too: **tilings by directly congruent copies** (rotations
and translations only), for every member of 5-II-1, 5-II-0, 5-III, 5-IV, 5-VI-1, 5-IX and 5-X and for 5-V, 5-VI-0 and
5-VII, and at the representative parameters of the paper's Table 4 for 5-I, 5-VIII-1, 5-VIII-0 and 5-XI to 5-XIV-0;
and the six achiral pieces (5-II-1, 5-II-0, 5-III, 5-IV, 5-V, 5-VII) are mapped onto themselves by a reflection. We
found no earlier machine-checked proof that Goldberg's pentahedra fill space (sources in the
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

def FillsSpaceDirect (P : Set Space) : Prop :=
  ∃ (ι : Type) (g : ι → Space ≃ᵃⁱ[ℝ] Space), IsTiling P g ∧
    ∀ i, LinearMap.det ((g i).linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = 1
```

`FillsSpaceDirect` (paper #129, Proposition 4): a tiling in which every isometry is proper (the determinant of its
linear part is `1`), so that every copy is directly congruent to the piece.

`Space` is `EuclideanSpace ℝ (Fin 3)`. Each piece is defined in `Challenge.lean` as the convex hull of its corners, in
Goldberg's free parameters; for example

```lean
theorem goldberg5II0_fillsSpace (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    FillsSpace (goldberg5II0 p q s)
theorem goldberg5XI_fillsSpace (a l : ℝ) (ha : 0 < a) (hl0 : 0 < l) (hl1 : l < 1) :
    FillsSpace (goldberg5XI a l)
theorem goldberg5IX_fillsSpaceDirect (a : ℝ) (ha0 : 0 < a) (ha2 : a < 2) : FillsSpaceDirect (goldberg5IX a)
theorem goldberg5XII_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5XII (1 / 2) 1)
```

53 compared theorems. From Theorem 1 and Corollary 3 (28): one `FillsSpace` statement for each of the nineteen entries (every member of each family), the
explicit lattice tilings of 5-II-0, 5-III and 5-IV, the cube's centre pyramid (`cubePyramid_fillsSpace`,
`cubePyramid_tiles_Z3`, and `goldberg5III_one_zero`: it is the member `r, s = 1, 0` of 5-III), the 5-II-0 member with
rhombus angle 120°, and the TRD trapezoid pyramid (`trdTrapezoidPyramid_congruent`, `trdTrapezoidPyramid_fillsSpace`).
From Proposition 4 (25): one `FillsSpaceDirect` statement for each of the nineteen entries (every member for ten of
them, the representative of Table 4 for the other nine), and six `…_achiral` statements (an isometry of determinant
`-1` maps the piece onto itself).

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
| Proposition 4, direct copies, every member | `goldberg5II1_fillsSpaceDirect`, `goldberg5II0_fillsSpaceDirect`, `goldberg5III_fillsSpaceDirect`, `goldberg5IV_fillsSpaceDirect`, `goldberg5VI1_fillsSpaceDirect`, `goldberg5IX_fillsSpaceDirect`, `goldberg5X_fillsSpaceDirect` | the ranges of Theorem 1 |
| Proposition 4, direct copies, single pieces | `goldberg5V_fillsSpaceDirect`, `goldberg5VI0_fillsSpaceDirect`, `goldberg5VII_fillsSpaceDirect` | none |
| Proposition 4, direct copies, representatives of Table 4 | `goldberg5I_fillsSpaceDirect_rep`, `goldberg5VIII1_fillsSpaceDirect_rep`, `goldberg5VIII0_fillsSpaceDirect_rep`, `goldberg5XI_fillsSpaceDirect_rep`, `goldberg5XII_fillsSpaceDirect_rep`, `goldberg5XIII1_fillsSpaceDirect_rep`, `goldberg5XIII0_fillsSpaceDirect_rep`, `goldberg5XIV1_fillsSpaceDirect_rep`, `goldberg5XIV0_fillsSpaceDirect_rep` | 5-I: `B = (4,0,0)`, `C = (1,3,0)`, lateral `(1,1,3)`; 5-VIII-1: `h, cot θ, W = 1, 1/2, 4`; 5-VIII-0: `1, 1/2`; 5-XI: `a, λ = 1/2, 1/3`; 5-XII: `a, h = 1/2, 1`; 5-XIII-1: `a, h, k = 1/2, 1, 1/3`; 5-XIII-0: `1/2, 1`; 5-XIV-1: `p, q, f = 1/2, 1, 1/3`; 5-XIV-0: `1/2, 1` |
| Proposition 4, the achiral pieces | `goldberg5II1_achiral`, `goldberg5II0_achiral`, `goldberg5III_achiral`, `goldberg5IV_achiral`, `goldberg5V_achiral`, `goldberg5VII_achiral` | every member (no hypothesis) |

Not stated in Lean (paper, Section 5): that the other thirteen pieces are chiral (Proposition 4; no proof that no
reflection maps them onto themselves is formalised); tilings by directly congruent copies for every member of 5-I,
5-VIII-1, 5-VIII-0 and 5-XI to 5-XIV-0 (the paper's Proposition 4 states them at the representative parameters only,
and those are proved); the exact Dehn invariants of Proposition 4; Goldberg's counts `n` and `p`; the corrections of the table (Theorem 2), which rest on exact computation outside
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
* `Direct`, `DirectCerts`, `DirectPenta` (Proposition 4): the determinant `idet` of an isometry (multiplicative,
  `1` or `-1`); `fillsSpaceDirect_of_achiral` (if a reflection maps `P` onto itself, every copy `g i '' P` with
  `idet (g i) = -1` is also the image of `P` under the proper isometry `σ.trans (g i)`, so any tiling gives a direct
  one); direct forms of the moving, splitting and stacking lemmas (`isTiling_of_split` exposes the tiling built by the
  split lemma); `Cert.properOK` (every placed motion has determinant `1`, decided in the kernel) and
  `Cert.fillsSpaceDirect`, `Cert.fillsSpaceDirect_conj`. 5-II-1, 5-II-0, 5-III, 5-IV, 5-V, 5-VII: achiral, so every
  member; 5-VI-0: the certificate of `Penta5VI0` has only proper motions; 5-VI-1, 5-IX, 5-X: halves of achiral parents
  exchanged by half-turns. 5-I, 5-VIII-1, 5-VIII-0: certificates `d5iCert` (the prism and its half-turn about an
  axis parallel to the lateral edge: columns of prisms), `d5viii1Cert`, `d5viii0Cert` (Goldberg's eight copies),
  generated by `scripts/gen_direct_certs.py` from the study data. 5-XI to 5-XIV-0: Goldberg's screws and half-turns
  have determinant `1`; the prisms with parallel ends of the column fill space directly at the representative
  parameters by the certificates `hexACert` … `hexDCert` (the prism and its half-turn about a vertical line, in the
  rational frame of the triangle `(0, 0), (1, 0), (0, 1)`), carried to the equilateral column by the frame map
  `(x, y, z) ↦ (x + y/2, (√3/2) y, z)`, which commutes with the linear part `diag(-1, -1, 1)` of that half-turn.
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

- `Challenge.lean`: the statement surface (definitions and statements, every proof `sorry`), 53 compared theorems; read
  this first.
- `Solution.lean`: the same definitions and statements with proofs.
- `GoldbergRevisited/`: the proof library (see the proof account).
- `comparator.json`: the 53 compared theorems and the permitted axioms.
- `checks/`: `DirectControl.lean` (six changed claims of Proposition 4, each rejected) and `DirectAxioms.lean` (the
  axioms of the 25 theorems of Proposition 4).
- `formalization.yaml`: metadata (v0.4).
- `CLAIMS.md`: each claim of the paper and the theorems that prove it.
- `scripts/`: `check-lean-sources.py`, `verify-comparator.sh` (Palomar template), `compare_statements.py` (the one
  definitions block), `gen_certs.py` and `gen_direct_certs.py` (certificate generators; read the study data).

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
For Proposition 4 (`checks/DirectControl.lean`, six errors expected and found): the 5-I prism with its point reflection
is a valid tiling certificate but `properOK` fails (determinant `-1`), and so does the prism certificate of
`TruncPrism`; the mirror image of the 5-I representative placed by the proper motions of `d5iCert` fails the separation
check; a reflection claimed of determinant `1` and a half-turn claimed of determinant `-1` are rejected; and the tiling
of the point-reflection certificate claimed direct is rejected. The same controls are proved as `false` evaluations
inside the library (`d5iPointCert_not_proper`, `prismCert_not_proper`, `d5iMirrorCert_check_fails`).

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
