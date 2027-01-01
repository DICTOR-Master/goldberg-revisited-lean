# Goldberg's Space-Filling Pentahedra in Lean

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-06-000062.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000062)

A Lean 4 / Mathlib formalisation of **Theorem 1, Theorem 2, Proposition 4 and Corollary 3 of DICTO's paper #129**, *Goldberg's Space-Fillers
Revisited: Knowns and Unknowns. Part I: The Pentahedra* (Version 2, 28 December 2026,
DICTO DOI: [10.5281/zenodo.25718614](https://doi.org/10.5281/zenodo.25718614); all versions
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
the six achiral pieces (5-II-1, 5-II-0, 5-III, 5-IV, 5-V, 5-VII) are mapped onto themselves by a reflection; and the
other thirteen are **chiral** (no reflection maps them onto themselves) at the representative parameters, as the
paper states, and for every member of 5-VI-1, 5-X, 5-VIII-0 and of 5-IX except `a = 1`. Not every member of the
thirteen families is chiral: 5-IX at `a = 1`, every right prism of 5-I, and one member each of 5-XIII-0 and 5-XIV-0
(the same solid, at `a, h = √2/4, 3√2/4` and `p = q = √2/4`) are achiral, also proved. The version numbers below are those of this repository. Version 3 adds Theorem 2:
Goldberg's Table II checked cell by cell against his constructions (334 printed cells, 25 in disagreement), and his
counts `n` and `p` for fifteen entries. Version 4 completes Proposition 4: **the Dehn invariant of every member of all
nineteen entries is zero**, from a general theorem (`periodicTiling_dehnSet`: a convex polytope with a lattice-periodic
tiling of space by congruent copies has Dehn invariant zero; the periodic case of a theorem of Debrunner, 1980); this
theorem and its modules `DehnPeriodic` and `DehnPrism` are the same as in DICTO's Part II entry,
PALOMAR-2026-12-12-000015 (its version 2), shared word for word; **every member** of 5-VIII-1, 5-XI,
5-XII, 5-XIII-1 and 5-XIV-1 is chiral in the paper's ranges; and the **complete achiral sets** of 5-I, 5-XIII-0 and
5-XIV-0 are determined (5-I: the right prisms and the prisms over an isosceles base with the lateral edge in its
mirror plane; one member each of 5-XIII-0 and 5-XIV-0). We found no earlier machine-checked proof that Goldberg's pentahedra fill space (sources in the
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

85 compared theorems. From Theorem 1 and Corollary 3 (28): one `FillsSpace` statement for each of the nineteen entries (every member of each family), the
explicit lattice tilings of 5-II-0, 5-III and 5-IV, the cube's centre pyramid (`cubePyramid_fillsSpace`,
`cubePyramid_tiles_Z3`, and `goldberg5III_one_zero`: it is the member `r, s = 1, 0` of 5-III), the 5-II-0 member with
rhombus angle 120°, and the TRD trapezoid pyramid (`trdTrapezoidPyramid_congruent`, `trdTrapezoidPyramid_fillsSpace`).
From Proposition 4 (42): one `FillsSpaceDirect` statement for each of the nineteen entries (every member for ten of
them, the representative of Table 4 for the other nine), six `…_achiral` statements (an isometry of determinant
`-1` maps the piece onto itself), thirteen `…_chiral` and `…_chiral_rep` statements (no isometry of determinant `-1`
maps the piece onto itself), and four statements giving achiral members of chiral families.
From Theorem 2 (9, version 3): `goldbergTable_pieces`, `goldbergTable_edges`, `goldbergTable_cells`,
`goldbergTable_counts`, `goldbergTable_sums`, `goldberg5VIII0_angleSum`, `goldberg5VI0_radicals`, `goldberg5I_lateral`,
and Goldberg's counts `goldbergRegions_filled`. Version 4 (6): `periodicTiling_dehnSet` (the general theorem, shared with
PALOMAR-2026-12-12-000015),
`goldbergPentahedra_dehnSet` (one conjunction of nineteen statements, one for each entry), `goldbergPentahedra_chiral`
(seven statements), `goldberg5I_achiral_iff`, `goldberg5I_achiral_apex` (three) and `goldbergPentahedra_ends` (six).
The statements of version 4 are grouped by family so that `Challenge.lean` stays within Palomar's limit of 1,000
lines; each conjunct is a theorem of the library under its own name (`goldberg5I_dehnSet` to `goldberg5XIV0_dehnSet`;
`Multi.goldberg5VIII1_chiral`, `Multi.goldberg5XI_chiral`, `Multi.goldberg5XII_chiral`, `Multi.goldberg5XIII1_chiral`,
`Multi.goldberg5XIV1_chiral`, `Multi.goldberg5XIII0_chiral`, `Multi.goldberg5XIV0_chiral`; `Multi.goldberg5I_chiral`,
`Multi.goldberg5I_achiral_apex0`, `_apexB`, `_apexC`; `Multi.g5XIII1_k0`, `Multi.g5XIV1_f0`, `Multi.g5XIV0_diag`,
`Multi.goldberg5XIII1_kh_chiral`, `Multi.goldberg5XIII1_chiral_closed`, `Multi.goldberg5XIV1_chiral_closed`).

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
| Proposition 4, the chiral pieces at the representatives of Table 4 | `goldberg5I_chiral_rep`, `goldberg5VI0_chiral`, `goldberg5VIII1_chiral_rep`, `goldberg5XI_chiral_rep`, `goldberg5XII_chiral_rep`, `goldberg5XIII1_chiral_rep`, `goldberg5XIII0_chiral_rep`, `goldberg5XIV1_chiral_rep`, `goldberg5XIV0_chiral_rep` | as for the direct copies |
| Proposition 4, the chiral pieces, every member | `goldberg5VI1_chiral`, `goldberg5IX_chiral`, `goldberg5X_chiral`, `goldberg5VIII0_chiral` | the ranges of Theorem 1; 5-IX also `a ≠ 1` |
| Proposition 4, achiral members of chiral families | `goldberg5IX_one_achiral`, `goldberg5I_right_achiral`, `goldberg5XIII0_achiral_member`, `goldberg5XIV0_achiral_member` | 5-IX `a = 1`; 5-I lateral edge `(0, 0, d₃)`; 5-XIII-0 `a, h = √2/4, 3√2/4`; 5-XIV-0 `p = q = √2/4` |
| Proposition 4, the achiral pieces | `goldberg5II1_achiral`, `goldberg5II0_achiral`, `goldberg5III_achiral`, `goldberg5IV_achiral`, `goldberg5V_achiral`, `goldberg5VII_achiral` | every member (no hypothesis) |
| Theorem 2, Table II against the constructions | `goldbergTable_pieces`, `goldbergTable_edges`, `goldbergTable_cells`, `goldbergTable_counts`, `goldbergTable_sums`, `goldberg5VIII0_angleSum`, `goldberg5VI0_radicals`, `goldberg5I_lateral` | the nineteen rows at the representatives of Table 4; `goldberg5I_lateral` for every member (`b₁, d₃ ≠ 0`) |
| Goldberg's counts `n` and `p` | `goldbergRegions_filled` | the regions of `goldbergRegions`, at the representatives |
| Proposition 4, Dehn invariants | `goldbergPentahedra_dehnSet` | every member of each entry: the ranges of Theorem 1, and wider for 5-II-1 (`p, q ≠ 0`, `0 ≤ sp ≤ h₀`, `h₀ > 0`), 5-VI-1 (`−1 ≤ k ≤ 1`), 5-IX (`0 ≤ a ≤ 2`), 5-X (`0 ≤ t ≤ 1`), 5-XII to 5-XIV-0 (`a, h, p, q, f ≥ 0` with positive sum, `0 ≤ k ≤ h`) |
| The general theorem behind the Dehn invariants | `periodicTiling_dehnSet` | any convex polytope (`IsPoly`) with a tiling (`IsTiling`) by the copies `G (k, x)`, `k < m`, `x ∈ ℤ³`, periodic in a lattice with basis `v` (dual vectors `d`) |
| Proposition 4, the chiral pieces, every member (two and three parameters) | `goldbergPentahedra_chiral` | 5-VIII-1 `h, c > 0`, `3hc < W`; 5-XI `a > 0`, `0 < l < 1`; 5-XII `a, h > 0`; 5-XIII-1 `a ≥ 0`, `0 < k < h`, not (`a = 0` and `h = 2k`); 5-XIV-1 `p, q ≥ 0`, `p + q > 0`, `f > 0`; 5-XIII-0 `a ≥ 0`, `h > 0`, not `a, h = √2/4, 3√2/4`; 5-XIV-0 `p, q ≥ 0`, `p + q > 0`, not `p = q = √2/4` |
| Proposition 4, the complete achiral set of 5-I | `goldberg5I_achiral_iff`, `goldberg5I_achiral_apex` (with `goldberg5I_right_achiral`) | `b₁, c₂, d₃ ≠ 0`: achiral exactly when `d₁ = d₂ = 0`, or `|c| = |b|` and `d·(b − c) = 0`, or `|c − b| = |b|` and `d·c = 0`, or `|c − b| = |c|` and `d·b = 0` |
| The ends of the ranges of 5-XIII-1 and 5-XIV-1 | `goldbergPentahedra_ends` | `k = 0` is 5-XIII-0, `f = 0` is 5-XIV-0, 5-XIV-0 on `p = q` is 5-XIII-0 with `h = 3a`; `k = h` chiral for `a ≥ 0`, `h > 0`; closed ranges `0 ≤ k ≤ h`, `f ≥ 0` with the exceptions named |

Not stated in Lean (paper, Section 5): tilings by directly congruent copies for every member of 5-I,
5-VIII-1, 5-VIII-0 and 5-XI to 5-XIV-0 (the paper's Proposition 4 states them at the representative parameters only,
and those are proved); the cells of the table and Goldberg's counts `n` and `p` away from the representatives of
Table 4 (Theorem 2 is proved at the representatives; `goldberg5I_lateral` for every member); the computed values of
the paper's Table 3 for the cells in disagreement, other than the three lengths of 5-VI-0 and the angle sum of
5-VIII-0; the classes A, B and C of Theorem 2 and the count of 22 misprints (they concern the printed page); the three
statements of Goldberg's text taken up in the paper's Section 4; Goldberg's `n` for 5-V, 5-VI-1, 5-VI-0 and 5-VII (the
regions are stated for the other fifteen entries; for 5-XI the count 6 is that of the construction, the column `p`
being cut off in the copy used); that the right prisms
`a = 0`, `h = 2k` of 5-XIII-1, `a = 0` of 5-XII and `p = q = 0` of 5-XIV-1 are achiral (they lie outside the paper's
ranges `a, p, q > 0`). Whether the list of space-filling pentahedra is complete is open. Each family is taken up to
similarity; the ranges of Theorem 1 are Goldberg's open ranges. At the ends, version 4 states the pieces `k = 0`,
`k = h` of 5-XIII-1 and `f = 0` of 5-XIV-1 (`goldbergPentahedra_ends`), the Dehn statement holds on the closed
ranges listed in the table above, and the chirality statements of 5-XIII-1, 5-XIII-0, 5-XIV-1 and 5-XIV-0 include
`a = 0`, `p = 0` and `q = 0` (`goldbergPentahedra_chiral`); that a piece fills space is not stated at any end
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
* `Chiral`, `ChiralPenta` (Proposition 4, chirality): an isometry `σ` mapping a convex polytope onto itself maps
  extreme points to extreme points (`extreme_map`); each corner is the only maximum of a linear functional
  (`extreme_of_lin`, by Krein–Milman), so `σ` permutes the corners, keeping the squared distances; for determinant
  `-1` it reverses the orientation `det(c₁ - c₀, c₂ - c₀, c₃ - c₀)` (`rdet_map`, `chiral_core`). A search over the
  corner maps, pruned by the distances, decided in the kernel (`chk5`, `chk6`), shows that no such map exists. The
  corners may be polynomials in one parameter: a polynomial has no zero on `lo < t < hi` when the coefficients of
  `(1 + s)^m p((lo + hi s)/(1 + s))` have one sign (`nzI`), so one search covers a whole interval (5-IX on
  `0 < a < 1` and `1 < a < 2`); 5-VIII-0 reduces to its one parameter `c` by the homothety by `h`; pieces of the
  column are handled in the frame of `hexL` with its Gram form. Data from `scripts/gen_chiral.py`, which runs the same
  search in rational arithmetic. Achiral members by explicit reflections (for 5-XIII-0 and 5-XIV-0 the reflection in
  the plane through three corners, with entries in `√2`).
* `TableBasic`, `TableRows`, `TableTheorems`, `Region`, `RegionCerts` (Theorem 2, version 3): the nineteen rows of
  Table II at Goldberg's constructions (corners in a rational frame, printed lengths and angles as expressions),
  generated by `scripts/gen_table.py` and `scripts/gen_region.py` from `scripts/pentahedra.py`; `table_cells` decides
  each of the 334 printed cells; `RCert.filledBy` turns a checked region certificate into `FilledBy P n R` (`n` copies
  of the piece with disjoint interiors make up the region exactly), which gives Goldberg's counts.
* `DehnCanon/` (a second library of this repository, namespace `DehnCanon.Library`): the Dehn invariant of a set
  `dehnSet`, in `ℝ ⊗[ℚ] (ℝ / ℚπ)`, with its dissection theorem, its invariance under isometries and its scaling law;
  its fourteen modules are modules of DICTO's entry on Hilbert's third problem (dehn-canon-lean,
  PALOMAR-2026-11-20-000003), unchanged. The definitions block of `Challenge.lean` (and so `Statement`) repeats its definitions in the
  namespace `DehnCanon`, at its end, and `Solution.lean` uses the library theorems through them (the two copies unfold to the
  same terms). That each piece is a convex polytope in the sense of `IsPoly`, which the edge-sum reading of `dehnSet`
  needs, is proved in the library (`tp_isPoly` for the truncated prisms, `isPoly_of_image` and `isPoly_linear_image`
  for their images, `isPoly_g5V` and the like for the certificate pieces) and is not among the compared statements.
* `DehnPeriodic`, `DehnPrism`, `DehnPenta` (Proposition 4, Dehn invariants, version 4; `DehnPeriodic` and `DehnPrism`
  are the same files as in DICTO's Part II entry, PALOMAR-2026-12-12-000015): `dehnSet_eq_zero_of_periodic`
  and `dehnSet_eq_zero_of_isTiling`: a convex polytope with a lattice-periodic tiling of space by congruent copies
  (finitely many classes modulo the lattice) has Dehn invariant zero. Proof: the tiles and a fundamental
  parallelepiped are two dissections of the same region up to lattice translations, so `m · D(P)` is the invariant of
  the parallelepiped, which is zero (`Frame.dehnSet_cell`: the parallelepiped doubled is eight translates of itself,
  so `2 D = 8 D`). No dihedral angle is computed. `dehnSet_eq_zero_of_parts`: `n ≥ 1` congruent copies of `P` making a
  polytope of Dehn invariant zero force `D(P) = 0`; `Cert.dehnSet_piece`, `Cert.dehnSet_conj` for the pieces of
  tiling certificates and their images under the linear maps of `Transfer`; `tp_isPoly`, `dehnSet_tp_prism`,
  `dehnSet_tp_split`, `dehnSet_tp_stack3`, `dehnSet_split2` for truncated triangular prisms. Each of the nineteen
  theorems `goldberg5…_dehnSet` follows the proof that the piece fills space.
* `ChiralMulti`, `ChiralMultiCerts`, `ChiralMultiCerts2`, `ChiralPentaMulti`, `ChiralPentaEnds` (Proposition 4,
  chirality of every member, version 4; namespace `GoldbergRevisited.Multi`): the corners are polynomials in up to
  three parameters and the sign test is on a box whose sides are `lo < t < hi`, `lo < t` or `t = c`: substitute
  `t = (lo + hi s)/(1 + s)` (or `t = lo + s`) in each variable; if all coefficients of the result are nonnegative
  and one is positive, the polynomial is positive on the box (`posB_sound`, `nzB_sound`; the coefficient test of
  Bernstein and Pólya, exact rationals, decided by `decide +kernel`). The search over corner maps (`chk6M`, `chk5M`)
  closes a branch when a squared-distance difference has no zero on the box; at a full distance-keeping map it may
  use a combination `Σ q · (d(π i, π j) − d(i, j))` with polynomial multipliers `q` (a Positivstellensatz-type
  certificate; the multipliers were found by a linear programme and are checked exactly in Lean), and otherwise the
  orientation must be kept. Boxes are covered by a tree of cuts (`Tr`, `chkT`, `chkT5`); the theorems are
  `chiral6M`, `chiral5M`. `√3` never enters the polynomials: the frame of the column is carried by its rational Gram
  form (`gH`; `gL` for heights in units of `√2/4`). Data from `scripts/gen_chiral_multi.py`.
* `ChiralPrism` (the complete achiral set of 5-I, version 4): an isometry of the prism onto itself permutes the
  corners and keeps the two relations between them (the lateral edges are equal vectors), so only 12 of the 720
  corner maps can occur (`prism_maps`, decided in the kernel); the 6 that reverse the orientation keep the distances
  only on four sets given by polynomial equations in the Gram matrix of `b, c, d` (`goldberg5I_chiral`), and on each
  set an explicit reflection maps the prism onto itself (`goldberg5I_achiral_right`, `_apex0`, `_apexB`, `_apexC`);
  together `goldberg5I_achiral_iff`. The four sets were first determined outside Lean (`scripts/achiral_5I.py`).
* `DehnPentaControls`, `ChiralMultiControls`, `ChiralPrismControls`: controls of version 4 proved inside the library
  (see Controls below).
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
  his constructions (the paper classes 22 as misprints with clear print and 3 as not certain in the copy used, and gives
  the computed values; the classes are not Lean statements).

## Literature and sources checked

As listed in the paper (Section 7): Goldberg 1972 and 1974 (read in full), Goldberg 1974 on three tetrahedral families,
Federico 1975 (Table I); Grünbaum and Shephard 1980, the Handbook chapter on tilings (Harriss, Schattschneider and
Senechal 2017) and Schulte's survey (read in part); web searches of 6 December 2026 on formal proofs of space-filling
polyhedra (Lean, Coq, Isabelle) and on corrections of Goldberg's table. We found no earlier formalisation of these
statements and no published correction of the table in the sources checked.

## Files

- `Challenge.lean`: the statement surface (definitions and statements, every proof `sorry`), 85 compared theorems; read
  this first.
- `Solution.lean`: the same statements with proofs; the definitions come from
  `GoldbergRevisited/Statement.lean`.
- `GoldbergRevisited/`: the proof library (see the proof account).
- `DehnCanon/`: the Dehn invariant library (from DICTO's dehn-canon-lean, PALOMAR-2026-11-20-000003), used by the Dehn theorems.
- `comparator.json`: the 85 compared theorems and the permitted axioms.
- `checks/`: `DirectControl.lean` and `ChiralControl.lean` (six changed claims each, for the direct copies and for
  chirality, each rejected) and `DirectAxioms.lean` (the axioms of the 42 theorems of Proposition 4);
  `TableControl.lean` (eight wrong claims about the table and the counts, each rejected) and `TableAxioms.lean`;
  `DehnChiralControl.lean` (sixteen wrong claims about the Dehn invariants and the chirality of every member, each
  rejected) and `DehnChiralAxioms.lean` (the axioms of the six theorems of version 4).
- `formalization.yaml`: metadata (v0.4).
- `CLAIMS.md`: each claim of the paper, and each further claim of this entry, with the theorems that prove it.
- `scripts/`: `check-lean-sources.py`, `verify-comparator.sh` (Palomar template), `compare_statements.py` (the one
  definitions block), `gen_certs.py` and `gen_direct_certs.py` (certificate generators; read the study data), `gen_chiral.py` (the search
  data of `ChiralPenta`), `pentahedra.py`, `gen_table.py` and `gen_region.py` (the rows and the region certificates
  of Theorem 2), `gen_chiral_multi.py` (the box certificates of `ChiralMultiCerts`, `ChiralMultiCerts2`) and
  `achiral_5I.py` (the exact determination of the achiral set of 5-I outside Lean).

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
inside the library (`d5iPointCert_not_proper`, `prismCert_not_proper`, `d5iMirrorCert_check_fails`). For chirality
(`checks/ChiralControl.lean`, six errors expected and found): the search claimed to pass for the achiral 5-VII and for
a right prism of 5-I, the 5-IX search on `0 < a < 2` (which contains the achiral `a = 1`), the interval sign test for
`t - 1` on `0 < t < 2`, extremality with the zero functional, and 5-IX claimed chiral at `a = 1`; the library proves
the first five evaluate to `false` (`chk_5VII_fails`, `chk_5IRight_fails`, `chk_5IX_wide_fails`, `nzI_root_fails`,
`extI_zero_fails`). For the Dehn invariants and the chirality of every member (`checks/DehnChiralControl.lean`,
sixteen errors expected and found): the Dehn theorems of 5-IX at `a = 3` and of 5-VIII-1 with `W < 3hc`; the
chirality theorems at the excluded members (the right prisms of 5-XII and 5-XIII-1, 5-VIII-1 with `W < 3hc`, the
achiral members of 5-XIII-0 and 5-XIV-0, also as the ends `k = 0` and `f = 0`); the sign test on a box with a zero,
the search of 5-XIV-1 without its combination and of 5-XII on a box containing the right prisms, each claimed true;
a right prism and an isosceles oblique prism of 5-I claimed chiral, the representative of 5-I claimed achiral, and
the twelve corner maps claimed without injectivity. Inside the library: the regular tetrahedron, whose Dehn
invariant is not zero, has no lattice-periodic tiling (`tetra_no_periodic_tiling`, so the general theorem has
content); `control_nzB_zero`, `control_5XII_right`, `control_5XIII0_wide`, `control_5XIV1_plain`, `control_gap`
and the other `false` evaluations of `ChiralMultiControls`; a member of each of the four achiral sets of 5-I is
achiral and the representative is chiral (`control_5I_right`, `control_5I_apex0`, `control_5I_apexB`,
`control_5I_apexC`, `control_5I_rep`), so no hypothesis of the chirality theorem of 5-I can be dropped.

Submission, when the author decides: <https://submit.palomar-registry.org/>.

### About the GitHub workflow

The library and its documentation build in the GitHub workflow, but the free hosted runner does not have the memory for
the full three-kernel comparator on this library (the run is stopped while one kernel replays the solution). On a
larger machine every module builds with the standard axioms only, `scripts/compare_statements.py` finds the
statements of `Challenge.lean` and `Solution.lean` the same, and the wrong claims of `checks/DehnChiralControl.lean`
and `checks/TableControl.lean` are rejected. The three-kernel comparator on this commit is the one run by Palomar's
own check. Palomar entry: PALOMAR-2026-12-06-000062.

## Authorship

DICTO: the project of revisiting Goldberg's space-filler papers and its title; the strict definition of filling space
used in the statements; the decision to prove every family for every member. The constructions are Goldberg's.
Computation, proofs, the Lean statements and proofs, and drafting were done with Claude (Anthropic); see
`formalization.yaml`, section `automation`. The paper has not had human peer review; no independent human line-by-line
audit of the Lean code has been made.

## Licence

Apache-2.0 (`LICENSE`). The paper is CC BY-SA 4.0.
