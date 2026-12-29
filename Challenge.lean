module

public import Mathlib

@[expose] public section

/-!
# Goldberg Revisited: all nineteen of Goldberg's space-filling pentahedra (every member of each family), the centre pyramid of the cube and the TRD trapezoid pyramid fill space

**What "fills space" means here.** `IsTiling P g` (for a family `g : ι → Space ≃ᵃⁱ[ℝ] Space` of isometries of
Euclidean 3-space: rotations, reflections and translations) says: `P` is a convex body (compact, convex, with
non-empty interior); the index type `ι` is countable; the copies `g i '' P` cover space; they have pairwise disjoint
interiors; and they are locally finite (every bounded set meets only finitely many copies). `FillsSpace P` says that
some such family exists. A flat (degenerate) set cannot satisfy it, since it has empty interior.

**Directly congruent copies (paper #129, Proposition 4).** `FillsSpaceDirect P` asks for such a tiling in which every
isometry `g i` is proper: the determinant of its linear part is `1`, so every copy is directly congruent to `P` (no
mirror images). The theorems `goldberg5…_fillsSpaceDirect` state it for every member of 5-II-1, 5-II-0, 5-III, 5-IV,
5-VI-1, 5-IX and 5-X and for 5-V, 5-VI-0 and 5-VII; the theorems `goldberg5…_fillsSpaceDirect_rep` state it for
5-I, 5-VIII-1, 5-VIII-0 and 5-XI to 5-XIV-0 at the representative parameters of the paper's Table 4. The theorems
`goldberg5…_achiral` state that an isometry of determinant `-1` maps each of 5-II-1, 5-II-0, 5-III, 5-IV (every
member), 5-V and 5-VII onto itself. The theorems `goldberg5…_chiral` and `goldberg5…_chiral_rep` state that no
isometry of determinant `-1` maps the other thirteen onto themselves: at the representatives of Table 4, and for every
member of 5-VI-1, 5-X, 5-VIII-0 and of 5-IX except `a = 1`; the theorems `…_achiral_member`, `goldberg5IX_one_achiral`
and `goldberg5I_right_achiral` give the achiral members of 5-IX, 5-I, 5-XIII-0 and 5-XIV-0.

**Informal statement.** The square pyramid whose base is a face of the unit cube and whose apex is the centre of the
cube fills space. The theorem `cubePyramid_tiles_Z3` states that there is a periodic tiling by six copies per period with
the integer lattice `ℤ³`; the placements are existential. Geometrically (a construction, not part of the statement) the
six copies can be taken one on each face of the cube. `intShift x`: the translation by the integer vector `x`. (M. Goldberg, "The space-filling pentahedra",
J. Combin. Theory A 13 (1972) 437–443, p. 441, "exploding a cube from its center into six square pyramids".)

**Families and pieces (Goldberg 1972, Table II).** `goldberg5II0 p q s` (5-II-0, trapezoidal pyramid): half of the
right prism over the rhombus with half-diagonals `p` (along `x`) and `q` (along `y`), cut by the planes `z = s x` and
`z = 2 s p - s x` and halved by the diagonal plane `y = 0`; corners `(-p, 0, -s p)`, `(0, q, 0)`, `(p, 0, s p)`,
`(-p, 0, 3 s p)`, `(0, q, 2 s p)`; the rhombus angle at `(-p, 0)` is `2 arctan (q / p)`. `goldberg5III r s` (5-III,
rhombic pyramid): the pyramid with apex the centre of the rhombohedron with edges `(r, s, s)`, `(s, r, s)`,
`(s, s, r)` over its face at the origin spanned by the first two edges. The three edges have equal lengths and equal
pairwise dot products `2 r s + s²`, so the rhombohedron has threefold symmetry about its body diagonal `x = y = z`
(a trigonal rhombohedron); every trigonal rhombohedron is similar to one of these, and it is non-degenerate exactly
when `r ≠ s` and `r + 2 s ≠ 0`. The theorem `goldberg5III_tiles_lattice` states that there is a periodic tiling by six
copies per period with the lattice of the rhombohedron's edges; the placements are existential. Geometrically (a
construction, not part of the statement) the six face pyramids from the centre fill the rhombohedron. `goldberg5IV r s` (5-IV, rhombic pyramid,
one third of a trigonal rhombohedron): the same rhombohedron cut into three pyramids from its 3-fold vertex `0` to
the three faces at the opposite vertex; the piece has apex `0` over the face `u + v + w`, `w + u`, `w`, `w + v`
(`u, v, w` the edges above). The theorem `goldberg5IV_tiles_lattice` states that there is a periodic tiling by three
copies per period with the lattice of the rhombohedron's edges; the placements are existential. Geometrically (a
construction, not part of the statement) the rotations by `0, 120, 240` degrees about `x = y = z` place the three pyramids
in the rhombohedron. `goldberg5V` (5-V,
truncated prism): half of the regular sphenoid (Sommerville No. 1) with corners
`(-1, 0, 0)`, `(1, 0, 0)`, `(0, -1, 1)`, `(0, 1, 1)`, cut by the plane `z = 1/2` midway between its two edges of
length 2. `goldberg5VI0` (5-VI-0): `goldberg5V` cut by the plane `x = y` through its 2-fold axis. `goldberg5VII`
(5-VII): `goldberg5V` cut by its mirror plane `y = 0`. `trdTrapezoidPyramid`: the trapezoid pyramid of the
trapezo-rhombic dodecahedron (corners `A (0, 0, 0)`, `B (1, -2, -1)`, `C (1, -2, 1)`, `F (2, -1, -2)`,
`G (2, -1, 2)` in the frame `e₁ = (1/3, 0, 0)`, `e₂ = (1/6, √3/6, 0)`, `e₃ = (0, 0, √6/12)`).

**The remaining pieces (Goldberg 1972, Table II; 1974, Table II part 3), each with its free parameters.**
`goldberg5I b₁ c₁ c₂ d₁ d₂ d₃` (5-I, triangular prism): base `0, (b₁, 0, 0), (c₁, c₂, 0)`, lateral edge
`(d₁, d₂, d₃)`; every triangular prism is congruent to one of these. `goldberg5II1 p q s h₀` (5-II-1, truncated
prism): the right prism over the rhombus with half-diagonals `p` (along `x`) and `q` (along `y`), cut by the planes
`z = s x` and `z = 2 h₀ - s x` and halved by the diagonal plane `y = 0` (`h₀ = s p` gives 5-II-0).
`goldberg5VI1 k` (5-VI-1): `goldberg5V` cut by the plane `x = k y` through its 2-fold axis (`k = 1` gives 5-VI-0).
`goldberg5VIII1 h c W`, `goldberg5VIII0 h c` (5-VIII-1, 5-VIII-0; Goldberg 1972, Fig. 1): a quarter of the prism
over the isosceles trapezoid `0 ≤ z ≤ h`, `c z ≤ x ≤ W - c z` (`c = cot θ`, `θ` the base angle) between `y = 0` and
`y = h`: the vertical cut `x - c y = W/2 - h c/2` through the centre, then the diagonal plane `y + z = h` of the
square end; `W = 3 h c` gives 5-VIII-0. `goldberg5IX a` (5-IX): the centre pyramid of the cube `[-1, 1]³` over the
face `z = -1`, cut by the vertical plane through its apex and `(-1, 1 - a, -1)`, `(1, a - 1, -1)`. `goldberg5X t`
(5-X): the pyramid with apex `0` over the face `w + span(u, v)` of the rhombohedron `u, v, w = (-1, 1, 1),
(1, -1, 1), (1, 1, -1)`, cut through apex and altitude by the plane through `(1 - t, 1 + t, 1 - t)` and
`(1 + t, 1 - t, t - 1)`. The 1974 pieces lie in the column over the equilateral triangle `O₁ = (0, 0)`,
`O₂ = (1, 0)`, `O₃ = (1/2, √3/2)`: `goldberg5XII a h` (5-XII) has corners at heights `0, a, 2a` and
`3a + h, a + h, 2a + h` over `O₁, O₂, O₃`; `goldberg5XIII1 a h k`, `goldberg5XIII0 a h` (5-XIII-1, 5-XIII-0) are
5-XII halved through its 2-fold axis by the plane meeting the edges over `O₂`, `O₃` at heights `a + h - k`,
`2a + k`; `goldberg5XIV1 p q f`, `goldberg5XIV0 p q` (5-XIV-1, 5-XIV-0) have corners at heights `0, p, p + q` and
`2p + q + f, 2p + 2q + f, p + q + f`; `goldberg5XI a l` (5-XI) is the tetrahedron `A (O₁, 0)`, `D (O₂, a)`,
`C' (O₃, 2a)`, `D' (O₁, 3a)` cut through its 2-fold axis by the plane through the point `B` of `AC'` with
`C'B = l · C'A`.

**Goldberg's Table II (paper #129, Theorem 2).** `goldbergTable` holds the nineteen rows of the table at Goldberg's own
construction (the representatives of Table 4): the corners in a rational frame (`framePt`), each column's edge with
one further corner of each of its two facets, and the printed cells as written (`LE`, `AE`; Goldberg's letters by
their defining cells). `Row.holds` says what a printed cell claims: the length (`Row.len`) or the dihedral angle
(`Row.ang`, the angle between the two facets, `dihedral`) has the printed value. `goldbergDisagreements` lists the 25
cells that fail. `goldbergRegions` lists the regions that Goldberg says `n` (or `p`) copies fill; `FilledBy P n R`:
`n` isometric copies of `P` with pairwise disjoint interiors make up `R` exactly.
-/

namespace GoldbergRevisited

open Set

/-- Euclidean 3-space -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- `P` is a convex body: compact, convex, with non-empty interior -/
def IsConvexBody (P : Set Space) : Prop :=
  IsCompact P ∧ Convex ℝ P ∧ (interior P).Nonempty

/-- **the isometric copies `g i '' P` tile space**: (d) `P` is a convex body (compact, convex, non-empty
interior), the index type is countable, and the copies (a) cover space, (b) have pairwise disjoint interiors, and
(c) are locally finite: every bounded set meets only finitely many of them -/
def IsTiling {ι : Type} (P : Set Space) (g : ι → Space ≃ᵃⁱ[ℝ] Space) : Prop :=
  IsConvexBody P ∧ Countable ι ∧ (⋃ i, g i '' P) = univ ∧
    (Pairwise fun i j => Disjoint (interior (g i '' P)) (interior (g j '' P))) ∧
    ∀ B : Set Space, Bornology.IsBounded B → {i | (g i '' P ∩ B).Nonempty}.Finite

/-- **`P` fills space**: some family of isometric copies of `P` (rotations, reflections, translations) is a
tiling in the sense of `IsTiling` -/
def FillsSpace (P : Set Space) : Prop :=
  ∃ (ι : Type) (g : ι → Space ≃ᵃⁱ[ℝ] Space), IsTiling P g

/-- **`P` fills space by directly congruent copies**: some tiling `IsTiling P g` in which every isometry `g i` is
proper, that is, the linear part of `g i` has determinant `1` (rotations and translations and their compositions;
no reflections, so every copy `g i '' P` is directly congruent to `P`) -/
def FillsSpaceDirect (P : Set Space) : Prop :=
  ∃ (ι : Type) (g : ι → Space ≃ᵃⁱ[ℝ] Space), IsTiling P g ∧
    ∀ i, LinearMap.det ((g i).linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = 1

/-- the translation of space by the integer vector `x` -/
noncomputable def intShift (x : Fin 3 → ℤ) : Space ≃ᵃⁱ[ℝ] Space :=
  AffineIsometryEquiv.constVAdd ℝ Space (WithLp.toLp 2 fun i => (x i : ℝ))

/-- the centre pyramid of the unit cube: the convex hull of the face `z = 0` of `[0,1]³` and the centre -/
def cubePyramid : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, 0], !₂[1, 1, 0], !₂[0, 1, 0], !₂[1 / 2, 1 / 2, 1 / 2]}

/-- Goldberg's 5-II-0 (trapezoidal pyramid) with rhombus half-diagonals `p`, `q` and slope `s` -/
def goldberg5II0 (p q s : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[-p, 0, 3 * (s * p)], !₂[0, q, 2 * (s * p)]}

/-- Goldberg's 5-III (rhombic pyramid): the centre pyramid on one face of the rhombohedron with edge vectors
`(r, s, s)`, `(s, r, s)`, `(s, s, r)` -/
def goldberg5III (r s : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[r, s, s], !₂[r + s, r + s, 2 * s], !₂[s, r, s],
    !₂[(r + 2 * s) / 2, (r + 2 * s) / 2, (r + 2 * s) / 2]}

/-- the TRD trapezoid pyramid, in Euclidean coordinates -/
def trdTrapezoidPyramid : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, -(√3 / 3), -(√6 / 12)], !₂[0, -(√3 / 3), √6 / 12],
    !₂[1 / 2, -(√3 / 6), -(√6 / 6)], !₂[1 / 2, -(√3 / 6), √6 / 6]}

/-- Goldberg's 5-IV (rhombic pyramid, one third of a rhombohedron): apex the 3-fold vertex `0` of the rhombohedron
with edge vectors `(r, s, s)`, `(s, r, s)`, `(s, s, r)`, over the face at the opposite vertex spanned from `(s, s, r)` -/
def goldberg5IV (r s : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[r + 2 * s, r + 2 * s, r + 2 * s], !₂[r + s, 2 * s, r + s], !₂[s, s, r],
    !₂[2 * s, r + s, r + s]}

/-- Goldberg's 5-V (truncated prism): half of the regular sphenoid Sommerville No. 1 -/
def goldberg5V : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2, 1 / 2], !₂[1, 0, 0],
    !₂[1 / 2, 1 / 2, 1 / 2], !₂[1 / 2, -1 / 2, 1 / 2]}

/-- Goldberg's 5-VI-0 (pyramid): half of 5-V, cut by the plane `x = y` through its 2-fold axis -/
def goldberg5VI0 : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2, 1 / 2], !₂[0, 0, 0],
    !₂[1 / 2, 1 / 2, 1 / 2]}

/-- Goldberg's 5-VII (truncated prism): half of 5-V, cut by its mirror plane `y = 0` -/
def goldberg5VII : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 0, 1 / 2], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[1, 0, 0],
    !₂[1 / 2, 0, 1 / 2], !₂[1 / 2, 1 / 2, 1 / 2]}

/-- Goldberg's 5-I (triangular prism) with base `0, (b₁, 0, 0), (c₁, c₂, 0)` and lateral edge `(d₁, d₂, d₃)` -/
def goldberg5I (b₁ c₁ c₂ d₁ d₂ d₃ : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[b₁, 0, 0], !₂[c₁, c₂, 0], !₂[d₁, d₂, d₃], !₂[b₁ + d₁, d₂, d₃],
    !₂[c₁ + d₁, c₂ + d₂, d₃]}

/-- Goldberg's 5-II-1 (truncated prism): half of the rhombic prism with half-diagonals `p`, `q` between the planes
`z = s x` and `z = 2 h₀ - s x` -/
def goldberg5II1 (p q s h₀ : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[-p, 0, 2 * h₀ + s * p], !₂[0, q, 2 * h₀],
    !₂[p, 0, 2 * h₀ - s * p]}

/-- Goldberg's 5-VI-1 (truncated prism): 5-V cut by the plane `x = k y` through its 2-fold axis -/
def goldberg5VI1 (k : ℝ) : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2, 1 / 2], !₂[0, 0, 0],
    !₂[k / 2, 1 / 2, 1 / 2], !₂[-(k / 2), -1 / 2, 1 / 2]}

/-- Goldberg's 5-VIII-1 (truncated prism, a quarter of a trapezoidal prism); `c = cot θ` -/
def goldberg5VIII1 (h c W : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, h, 0], !₂[h * c, 0, h], !₂[W / 2 - h * c / 2, 0, 0],
    !₂[W / 2 + h * c / 2, h, 0], !₂[W / 2 - h * c / 2, 0, h]}

/-- Goldberg's 5-VIII-0 (trapezoidal pyramid): 5-VIII-1 with `W = 3 h c` -/
def goldberg5VIII0 (h c : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, h, 0], !₂[h * c, 0, h], !₂[h * c, 0, 0], !₂[2 * (h * c), h, 0]}

/-- Goldberg's 5-IX (trapezoidal pyramid): half of the centre pyramid of a cube -/
def goldberg5IX (a : ℝ) : Set Space :=
  convexHull ℝ {!₂[-1, 1 - a, -1], !₂[1, a - 1, -1], !₂[0, 0, 0], !₂[-1, -1, -1], !₂[1, -1, -1]}

/-- Goldberg's 5-X (trapezoidal pyramid): half of a special 5-IV -/
def goldberg5X (t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1 - t, 1 + t, 1 - t], !₂[1 + t, 1 - t, t - 1], !₂[0, 0, 0], !₂[0, 2, 0], !₂[1, 1, -1]}

/-- Goldberg's 5-XI (truncated pyramid): half of the family-1 tetrahedron -/
def goldberg5XI (a l : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[(1 - l) / 2, (1 - l) * √3 / 2, 2 * a * (1 - l)], !₂[0, 0, 3 * a / 2],
    !₂[1, 0, a], !₂[3 / 4, √3 / 4, 3 * a / 2], !₂[1 - l, 0, a + 2 * a * l]}

/-- Goldberg's 5-XII (truncated prism): the augmented family-1 tetrahedron -/
def goldberg5XII (a h : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, 3 * a + h], !₂[1, 0, a + h],
    !₂[1 / 2, √3 / 2, 2 * a + h]}

/-- Goldberg's 5-XIII-1 (truncated prism): half of 5-XII -/
def goldberg5XIII1 (a h k : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, (3 * a + h) / 2],
    !₂[1, 0, a + h - k], !₂[1 / 2, √3 / 2, 2 * a + k]}

/-- Goldberg's 5-XIII-0 (trapezoidal pyramid): 5-XIII-1 with `k = 0` -/
def goldberg5XIII0 (a h : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, (3 * a + h) / 2], !₂[1, 0, a + h]}

/-- Goldberg's 5-XIV-1 (truncated prism): three per 120-degree screw period of an equilateral prism -/
def goldberg5XIV1 (p q f : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, p], !₂[1 / 2, √3 / 2, p + q], !₂[0, 0, 2 * p + q + f],
    !₂[1, 0, 2 * p + 2 * q + f], !₂[1 / 2, √3 / 2, p + q + f]}

/-- Goldberg's 5-XIV-0 (trapezoidal pyramid): 5-XIV-1 with `f = 0` -/
def goldberg5XIV0 (p q : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, p], !₂[1 / 2, √3 / 2, p + q], !₂[0, 0, 2 * p + q], !₂[1, 0, 2 * p + 2 * q]}

/-! ## Goldberg's Table II as printed (Theorem 2 of paper #129)

Each entry of Goldberg's Table II is a `Row`: the piece at one rational member of its family (`piece`, one of the
definitions above), its corners `A, B, C, D, E, F` (5-III, 5-IV: `A, B, C, D, E`; pyramids: `F = C`) as rational
coordinates in a frame (`framePt`), its edges in Goldberg's column order with one corner of each of the two facets
at the edge, and the printed cells, transcribed: lengths (`LE`) and dihedral angles (`AE`) in Goldberg's letters,
each letter fixed by one cell of its row (`ldefs`, `adefs`), the printed angle sum, and the true one. -/

/-- the component of `v` orthogonal to `e` -/
noncomputable def perpTo (e v : Space) : Space := v - (inner ℝ v e / inner ℝ e e) • e

/-- **the dihedral angle at the edge `PQ`** between the half-planes bounded by the line `PQ` that contain `R` and
`S`: the angle between the components of `R - P` and `S - P` orthogonal to `Q - P` -/
noncomputable def dihedral (P Q R S : Space) : ℝ :=
  InnerProductGeometry.angle (perpTo (Q - P) (R - P)) (perpTo (Q - P) (S - P))

/-- `PQ` is an edge of the convex set `K` where the facet through `R` meets the facet through `S`: the planes `PQR`
and `PQS` support `K`, and `S` lies strictly inside the half-space of the plane `PQR`, `R` inside that of `PQS` -/
def IsEdgeOf (K : Set Space) (P Q R S : Space) : Prop :=
  P ∈ K ∧ Q ∈ K ∧ R ∈ K ∧ S ∈ K ∧ P ≠ Q ∧
    ∃ n m : Space, inner ℝ n (Q - P) = 0 ∧ inner ℝ n (R - P) = 0 ∧ inner ℝ m (Q - P) = 0 ∧
      inner ℝ m (S - P) = 0 ∧ (∀ X ∈ K, inner ℝ n (X - P) ≤ 0 ∧ inner ℝ m (X - P) ≤ 0) ∧
      inner ℝ n (S - P) < 0 ∧ inner ℝ m (R - P) < 0

/-- the point with rational coordinates `u` in the Cartesian frame (`hex = false`) or in the frame of the
equilateral prism of the 1974 entries (`hex = true`: edges `(1, 0, 0)`, `(1/2, √3/2, 0)`, `(0, 0, 1)`) -/
noncomputable def framePt (hex : Bool) (u : Fin 3 → ℚ) : Space :=
  if hex then !₂[(u 0 : ℝ) + (u 1 : ℝ) / 2, (u 1 : ℝ) * √3 / 2, u 2] else !₂[u 0, u 1, u 2]

/-- a printed length: `len e` the length of the edge in column `e` (from `0`), `var c` Goldberg's letter `c`,
`num q` the number `q`, `rt q` the number `√q`, sums, differences, rational multiples, `hyp a b` = `√(a² + b²)` -/
inductive LE where
  | len (e : ℕ) | var (c : Char) | num (q : ℚ) | rt (q : ℚ)
  | add (a b : LE) | sub (a b : LE) | smul (q : ℚ) (a : LE) | hyp (a b : LE)

/-- a printed angle: `ang e` the dihedral angle at the edge in column `e`, `var c` Goldberg's letter `c`,
`pi q` = `q π`, sums, differences and rational multiples -/
inductive AE where
  | ang (e : ℕ) | var (c : Char) | pi (q : ℚ) | add (a b : AE) | sub (a b : AE) | smul (q : ℚ) (a : AE)

/-- a length cell: printed value, or not printed -/
inductive LCell where | val (x : LE) | blank

/-- an angle cell: printed value, or the dash of an edge of length `0` (the edge `CF` of a pyramid) -/
inductive ACell where | val (x : AE) | noEdge

/-- the value of a length expression without letters (`m e`: the length of edge `e`) -/
noncomputable def LE.eval0 (m : ℕ → ℝ) : LE → ℝ
  | .len e => m e | .var _ => 0 | .num q => q | .rt q => √(q : ℝ)
  | .add a b => a.eval0 m + b.eval0 m | .sub a b => a.eval0 m - b.eval0 m
  | .smul q a => q * a.eval0 m | .hyp a b => √(a.eval0 m ^ 2 + b.eval0 m ^ 2)

/-- the value of a printed length, each letter `c` replaced by its definition `d.lookup c` -/
noncomputable def LE.eval (d : List (Char × LE)) (m : ℕ → ℝ) : LE → ℝ
  | .len e => m e | .var c => ((d.lookup c).getD (.num 0)).eval0 m | .num q => q | .rt q => √(q : ℝ)
  | .add a b => a.eval d m + b.eval d m | .sub a b => a.eval d m - b.eval d m
  | .smul q a => q * a.eval d m | .hyp a b => √(a.eval d m ^ 2 + b.eval d m ^ 2)

/-- the value of an angle expression without letters (`m e`: the dihedral angle at edge `e`) -/
noncomputable def AE.eval0 (m : ℕ → ℝ) : AE → ℝ
  | .ang e => m e | .var _ => 0 | .pi q => q * Real.pi
  | .add a b => a.eval0 m + b.eval0 m | .sub a b => a.eval0 m - b.eval0 m | .smul q a => q * a.eval0 m

/-- the value of a printed angle, each letter `c` replaced by its definition `d.lookup c` -/
noncomputable def AE.eval (d : List (Char × AE)) (m : ℕ → ℝ) : AE → ℝ
  | .ang e => m e | .var c => ((d.lookup c).getD (.pi 0)).eval0 m | .pi q => q * Real.pi
  | .add a b => a.eval d m + b.eval d m | .sub a b => a.eval d m - b.eval d m | .smul q a => q * a.eval d m

/-- one entry of Goldberg's Table II at one member of its family -/
structure Row where
  sym : String
  hex : Bool
  piece : Set Space
  corners : List (Fin 3 → ℚ)
  edges : List (ℕ × ℕ × ℕ × ℕ)
  lens : List LCell
  angs : List ACell
  ldefs : List (Char × LE)
  adefs : List (Char × AE)
  printedSum : AE
  trueSum : AE

/-- corner `i` of the row -/
noncomputable def Row.pt (r : Row) (i : ℕ) : Space := framePt r.hex (r.corners.getD i 0)

/-- edge `e`: its ends `P, Q` and one further corner `R`, `S` of each facet at the edge -/
def Row.edge (r : Row) (e : ℕ) : ℕ × ℕ × ℕ × ℕ := r.edges.getD e (0, 0, 0, 0)

/-- the length of edge `e` -/
noncomputable def Row.len (r : Row) (e : ℕ) : ℝ := dist (r.pt (r.edge e).1) (r.pt (r.edge e).2.1)

/-- the dihedral angle at edge `e` -/
noncomputable def Row.ang (r : Row) (e : ℕ) : ℝ :=
  dihedral (r.pt (r.edge e).1) (r.pt (r.edge e).2.1) (r.pt (r.edge e).2.2.1) (r.pt (r.edge e).2.2.2)

/-- column `e` is an edge (its angle cell is not a dash) -/
def Row.isEdge (r : Row) (e : ℕ) : Bool := match r.angs.getD e .noEdge with | .val _ => true | .noEdge => false

/-- the printed cells: `(true, e)` the length, `(false, e)` the angle of column `e` -/
def Row.cells (r : Row) : List (Bool × ℕ) :=
  ((List.range r.lens.length).filter fun e => match r.lens.getD e .blank with | .val _ => true | .blank => false).map
    (true, ·) ++ (List.range r.angs.length).map (false, ·)

/-- **what a printed cell says**: the edge has the printed length, the dihedral angle has the printed value, a dash
says that the edge has length `0` -/
def Row.holds (r : Row) : Bool × ℕ → Prop
  | (true, e) => match r.lens.getD e .blank with | .val x => r.len e = x.eval r.ldefs r.len | .blank => True
  | (false, e) => match r.angs.getD e .noEdge with
    | .val x => r.ang e = x.eval r.adefs r.ang | .noEdge => r.pt (r.edge e).1 = r.pt (r.edge e).2.1

/-- the sum of the dihedral angles at the edges -/
noncomputable def Row.angleSum (r : Row) : ℝ := (((List.range r.angs.length).filter r.isEdge).map r.ang).sum

/-- the sum of the printed angle cells of the row -/
noncomputable def Row.rowSum (r : Row) : ℝ :=
  ((List.range r.angs.length).map fun e => match r.angs.getD e .noEdge with
    | .val x => x.eval r.adefs r.ang | .noEdge => 0).sum

/-- the triangular prism with base corners `o`, `o + u`, `o + v` and lateral edge `w` -/
def triPrism (o u v w : Space) : Set Space :=
  {z | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧ z = o + a • u + b • v + c • w}

/-- the parallelepiped with corner `o` and edges `u`, `v`, `w` -/
def parReg (o u v w : Space) : Set Space :=
  {z | ∃ a b c : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧ z = o + a • u + b • v + c • w}

/-- **Goldberg's count**: `n` copies of `P` (images under isometries) with pairwise disjoint interiors make up the
region `R` exactly -/
def FilledBy (P : Set Space) (n : ℕ) (R : Set Space) : Prop :=
  ∃ g : Fin n → Space ≃ᵃⁱ[ℝ] Space, (⋃ i, g i '' P) = R ∧
    Pairwise fun i j => Disjoint (interior (g i '' P)) (interior (g j '' P))

def row5I : Row :=
  { sym := "5-I", hex := false, piece := goldberg5I 4 1 3 1 1 3,
    corners := [![0, 0, 0], ![4, 0, 0], ![1, 3, 0], ![1, 1, 3], ![5, 1, 3], ![2, 4, 3]], edges := [(0, 1, 2, 3), (1, 2, 0, 4), (2, 0, 1, 3), (3, 4, 0, 5), (4, 5, 1, 3), (5, 3, 0, 4), (0, 3, 1, 2), (1, 4, 0, 2), (2, 5, 0, 1)],
    lens := [.val (.var 'c'), .val (.var 'a'), .val (.var 'b'), .val (.var 'c'), .val (.var 'a'), .val (.var 'b'), .val (.var 's'), .val (.var 's'), .val (.var 's')],
    angs := [.val (.var 'β'), .val (.var 'α'), .val (.var 'β'), .val (.sub (.pi 1) (.var 'β')), .val (.sub (.pi 1) (.var 'α')), .val (.sub (.pi 1) (.var 'γ')), .val (.var 'ξ'), .val (.var 'η'), .val (.sub (.sub (.pi 1) (.var 'ξ')) (.var 'η'))],
    ldefs := [('c', .len 0), ('a', .len 1), ('b', .len 2), ('s', .len 6)], adefs := [('β', .ang 0), ('α', .ang 1), ('γ', .sub (.pi 1) (.ang 5)), ('ξ', .ang 6), ('η', .ang 7)], printedSum := .pi 4, trueSum := .pi 4 }

def row5II1 : Row :=
  { sym := "5-II-1", hex := false, piece := goldberg5II1 2 1 (1 / 4) (3 / 2),
    corners := [![(-2), 0, (-1 / 2)], ![0, 1, 0], ![2, 0, (1 / 2)], ![(-2), 0, (7 / 2)], ![0, 1, 3], ![2, 0, (5 / 2)]], edges := [(0, 1, 2, 3), (1, 2, 0, 4), (2, 0, 1, 3), (3, 4, 0, 5), (4, 5, 1, 3), (5, 3, 0, 4), (0, 3, 1, 2), (1, 4, 0, 2), (2, 5, 0, 1)],
    lens := [.val (.var 'c'), .val (.var 'c'), .val (.var 'b'), .val (.var 'b'), .val (.var 'c'), .val (.var 'c'), .val (.add (.var 'u') (.smul 2 (.var 'a'))), .val (.add (.var 'u') (.var 'a')), .val (.var 'u')],
    angs := [.val (.var 'γ'), .val (.sub (.pi 1) (.var 'γ')), .val (.pi (1 / 2)), .val (.sub (.pi 1) (.var 'γ')), .val (.var 'γ'), .val (.pi (1 / 2)), .val (.smul (1 / 2) (.var 'α')), .val (.sub (.pi 1) (.var 'α')), .val (.smul (1 / 2) (.var 'α'))],
    ldefs := [('c', .len 0), ('b', .len 2), ('u', .len 8), ('a', .sub (.len 7) (.len 8))], adefs := [('γ', .ang 0), ('α', .sub (.pi 1) (.ang 7))], printedSum := .pi 4, trueSum := .pi 4 }

def row5II0 : Row :=
  { sym := "5-II-0", hex := false, piece := goldberg5II0 2 1 (1 / 4),
    corners := [![(-2), 0, (-1 / 2)], ![0, 1, 0], ![2, 0, (1 / 2)], ![(-2), 0, (3 / 2)], ![0, 1, 1], ![2, 0, (1 / 2)]], edges := [(0, 1, 2, 3), (1, 2, 0, 4), (2, 0, 1, 3), (3, 4, 0, 2), (4, 5, 1, 3), (5, 3, 0, 4), (0, 3, 1, 2), (1, 4, 0, 2), (2, 5, 2, 5)],
    lens := [.val (.var 'c'), .val (.var 'c'), .val (.var 'b'), .val (.var 'b'), .val (.var 'c'), .val (.var 'c'), .val (.smul 2 (.var 'a')), .val (.var 'a'), .val (.num 0)],
    angs := [.val (.var 'γ'), .val (.sub (.pi 1) (.var 'γ')), .val (.pi (1 / 2)), .val (.sub (.pi 1) (.var 'γ')), .val (.var 'γ'), .val (.pi (1 / 2)), .val (.smul (1 / 2) (.var 'α')), .val (.sub (.pi 1) (.var 'α')), .noEdge],
    ldefs := [('c', .len 0), ('b', .len 2), ('a', .len 7)], adefs := [('γ', .ang 0), ('α', .sub (.pi 1) (.ang 7))], printedSum := .sub (.pi 4) (.smul (1 / 2) (.var 'α')), trueSum := .sub (.pi 4) (.smul (1 / 2) (.var 'α')) }

def row5III : Row :=
  { sym := "5-III", hex := false, piece := goldberg5III 3 1,
    corners := [![0, 0, 0], ![3, 1, 1], ![4, 4, 2], ![1, 3, 1], ![(5 / 2), (5 / 2), (5 / 2)]], edges := [(0, 1, 2, 4), (1, 2, 0, 4), (2, 3, 0, 4), (3, 0, 1, 4), (4, 0, 1, 3), (4, 1, 0, 2), (4, 2, 1, 3), (4, 3, 0, 2)],
    lens := [.val (.var 'c'), .val (.var 'c'), .val (.var 'c'), .val (.var 'c'), .val (.var 'a'), .val (.var 'b'), .val (.var 'd'), .val (.var 'b')],
    angs := [.val (.sub (.pi (1 / 4)) (.var 'α')), .val (.sub (.pi (1 / 4)) (.var 'α')), .val (.add (.pi (1 / 4)) (.var 'α')), .val (.add (.pi (1 / 4)) (.var 'α')), .val (.pi (2 / 3)), .val (.sub (.pi 1) (.var 'β')), .val (.smul 2 (.var 'β')), .val (.sub (.pi 1) (.var 'β'))],
    ldefs := [('c', .len 0), ('a', .len 4), ('b', .len 5), ('d', .len 6)], adefs := [('α', .sub (.pi (1 / 4)) (.ang 0)), ('β', .sub (.pi 1) (.ang 5))], printedSum := .pi (11 / 3), trueSum := .pi (11 / 3) }

def row5IV : Row :=
  { sym := "5-IV", hex := false, piece := goldberg5IV 3 1,
    corners := [![5, 5, 5], ![4, 2, 4], ![1, 1, 3], ![2, 4, 4], ![0, 0, 0]], edges := [(0, 1, 2, 4), (1, 2, 0, 4), (2, 3, 0, 4), (3, 0, 1, 4), (4, 0, 1, 3), (4, 1, 0, 2), (4, 2, 1, 3), (4, 3, 0, 2)],
    lens := [.val (.var 'a'), .val (.var 'a'), .val (.var 'a'), .val (.var 'a'), .blank, .blank, .blank, .blank],
    angs := [.val (.smul (1 / 2) (.sub (.pi 1) (.var 'α'))), .val (.var 'α'), .val (.var 'α'), .val (.smul (1 / 2) (.sub (.pi 1) (.var 'α'))), .val (.pi (2 / 3)), .val (.pi (1 / 2)), .val (.sub (.pi 1) (.var 'α')), .val (.pi (1 / 2))],
    ldefs := [('a', .len 0)], adefs := [('α', .ang 1)], printedSum := .pi (11 / 3), trueSum := .pi (11 / 3) }

def row5V : Row :=
  { sym := "5-V", hex := false, piece := goldberg5V,
    corners := [![(-1), 0, 0], ![(-1 / 2), (1 / 2), (1 / 2)], ![(-1 / 2), (-1 / 2), (1 / 2)], ![1, 0, 0], ![(1 / 2), (1 / 2), (1 / 2)], ![(1 / 2), (-1 / 2), (1 / 2)]], edges := [(0, 1, 2, 3), (1, 2, 0, 4), (2, 0, 1, 3), (3, 4, 0, 5), (4, 5, 1, 3), (5, 3, 0, 4), (0, 3, 1, 2), (1, 4, 0, 2), (2, 5, 0, 1)],
    lens := [.val (.smul (1 / 2) (.rt 3)), .val (.num 1), .val (.smul (1 / 2) (.rt 3)), .val (.smul (1 / 2) (.rt 3)), .val (.num 1), .val (.smul (1 / 2) (.rt 3)), .val (.num 2), .val (.num 1), .val (.num 1)],
    angs := [.val (.pi (1 / 3)), .val (.pi (3 / 4)), .val (.pi (1 / 3)), .val (.pi (1 / 3)), .val (.pi (3 / 4)), .val (.pi (1 / 3)), .val (.pi (1 / 2)), .val (.pi (1 / 4)), .val (.pi (1 / 4))],
    ldefs := [], adefs := [], printedSum := .pi (23 / 6), trueSum := .pi (23 / 6) }

def row5VI1 : Row :=
  { sym := "5-VI-1", hex := false, piece := goldberg5VI1 (1 / 3),
    corners := [![(-1), 0, 0], ![(-1 / 2), (1 / 2), (1 / 2)], ![(-1 / 2), (-1 / 2), (1 / 2)], ![0, 0, 0], ![(1 / 6), (1 / 2), (1 / 2)], ![(-1 / 6), (-1 / 2), (1 / 2)]], edges := [(0, 1, 2, 3), (1, 2, 0, 4), (2, 0, 1, 3), (3, 4, 0, 5), (4, 5, 1, 3), (5, 3, 0, 4), (0, 3, 1, 2), (1, 4, 0, 2), (2, 5, 0, 1)],
    lens := [.val (.smul (1 / 2) (.rt 3)), .val (.num 1), .val (.smul (1 / 2) (.rt 3)), .val (.smul (1 / 2) (.rt 3)), .val (.num 1), .val (.smul (1 / 2) (.rt 2)), .val (.num 1), .val (.add (.num (1 / 2)) (.var 'a')), .val (.sub (.num (1 / 2)) (.var 'a'))],
    angs := [.val (.pi (1 / 3)), .val (.pi (3 / 4)), .val (.pi (1 / 3)), .val (.sub (.pi (1 / 2)) (.var 'α')), .val (.pi (1 / 2)), .val (.add (.pi (1 / 2)) (.var 'α')), .val (.pi (1 / 2)), .val (.pi (1 / 4)), .val (.pi (1 / 4))],
    ldefs := [('a', .sub (.len 7) (.num (1 / 2)))], adefs := [('α', .sub (.pi (1 / 2)) (.ang 3))], printedSum := .pi (47 / 12), trueSum := .pi (47 / 12) }

def row5VI0 : Row :=
  { sym := "5-VI-0", hex := false, piece := goldberg5VI0,
    corners := [![(-1), 0, 0], ![(-1 / 2), (1 / 2), (1 / 2)], ![(-1 / 2), (-1 / 2), (1 / 2)], ![0, 0, 0], ![(1 / 2), (1 / 2), (1 / 2)], ![(-1 / 2), (-1 / 2), (1 / 2)]], edges := [(0, 1, 2, 3), (1, 2, 0, 4), (2, 0, 1, 3), (3, 4, 0, 2), (4, 5, 1, 3), (5, 3, 0, 4), (0, 3, 1, 2), (1, 4, 0, 2), (2, 5, 2, 5)],
    lens := [.val (.num (3 / 2)), .val (.num 1), .val (.num (3 / 2)), .val (.num 3), .val (.num 2), .val (.num 3), .val (.num 1), .val (.num 1), .val (.num 0)],
    angs := [.val (.pi (1 / 3)), .val (.pi (3 / 4)), .val (.pi (1 / 3)), .val (.pi (1 / 3)), .val (.pi (1 / 2)), .val (.pi (2 / 3)), .val (.pi (1 / 2)), .val (.pi (1 / 4)), .noEdge],
    ldefs := [], adefs := [], printedSum := .pi (11 / 3), trueSum := .pi (11 / 3) }

def row5VII : Row :=
  { sym := "5-VII", hex := false, piece := goldberg5VII,
    corners := [![(-1), 0, 0], ![(-1 / 2), 0, (1 / 2)], ![(-1 / 2), (1 / 2), (1 / 2)], ![1, 0, 0], ![(1 / 2), 0, (1 / 2)], ![(1 / 2), (1 / 2), (1 / 2)]], edges := [(0, 1, 2, 3), (1, 2, 0, 4), (2, 0, 1, 3), (3, 4, 0, 5), (4, 5, 1, 3), (5, 3, 0, 4), (0, 3, 1, 2), (1, 4, 0, 2), (2, 5, 0, 1)],
    lens := [.val (.smul (1 / 2) (.rt 2)), .val (.num (1 / 2)), .val (.smul (1 / 2) (.rt 3)), .val (.smul (1 / 2) (.rt 2)), .val (.num (1 / 2)), .val (.smul (1 / 2) (.rt 3)), .val (.num 2), .val (.num 1), .val (.num 1)],
    angs := [.val (.pi (1 / 2)), .val (.pi (3 / 4)), .val (.pi (1 / 3)), .val (.pi (1 / 2)), .val (.pi (3 / 4)), .val (.pi (1 / 3)), .val (.pi (1 / 4)), .val (.pi (1 / 2)), .val (.pi (1 / 4))],
    ldefs := [], adefs := [], printedSum := .pi (25 / 6), trueSum := .pi (25 / 6) }

def row5VIII1 : Row :=
  { sym := "5-VIII-1", hex := false, piece := goldberg5VIII1 1 (1 / 2) 4,
    corners := [![0, 0, 0], ![0, 1, 0], ![(1 / 2), 0, 1], ![(7 / 4), 0, 0], ![(9 / 4), 1, 0], ![(7 / 4), 0, 1]], edges := [(0, 1, 2, 3), (1, 2, 0, 4), (2, 0, 1, 3), (3, 4, 0, 5), (4, 5, 1, 3), (5, 3, 0, 4), (0, 3, 1, 2), (1, 4, 0, 2), (2, 5, 0, 1)],
    lens := [.val (.var 'c'), .val (.hyp (.var 'c') (.var 'd')), .val (.var 'd'), .val (.var 'd'), .val (.hyp (.var 'c') (.var 'd')), .val (.var 'c'), .val (.add (.var 'u') (.var 'a')), .val (.add (.var 'u') (.smul 2 (.var 'a'))), .val (.var 'u')],
    angs := [.val (.pi (1 / 2)), .val (.var 'β'), .val (.sub (.pi 1) (.var 'α')), .val (.var 'α'), .val (.sub (.pi 1) (.var 'β')), .val (.pi (1 / 2)), .val (.pi (1 / 2)), .val (.pi (1 / 4)), .val (.pi (1 / 4))],
    ldefs := [('c', .len 0), ('d', .len 2), ('u', .len 8), ('a', .sub (.len 6) (.len 8))], adefs := [('β', .ang 1), ('α', .ang 3)], printedSum := .pi 4, trueSum := .pi 4 }

def row5VIII0 : Row :=
  { sym := "5-VIII-0", hex := false, piece := goldberg5VIII0 1 (1 / 2),
    corners := [![0, 0, 0], ![0, 1, 0], ![(1 / 2), 0, 1], ![(1 / 2), 0, 0], ![1, 1, 0], ![(1 / 2), 0, 1]], edges := [(0, 1, 2, 3), (1, 2, 0, 4), (2, 0, 1, 3), (3, 4, 0, 2), (4, 5, 1, 3), (5, 3, 0, 4), (0, 3, 1, 2), (1, 4, 0, 2), (2, 5, 2, 5)],
    lens := [.val (.var 'c'), .val (.hyp (.var 'c') (.var 'd')), .val (.var 'd'), .val (.var 'd'), .val (.hyp (.var 'c') (.var 'd')), .val (.var 'c'), .val (.add (.var 'u') (.var 'a')), .val (.add (.var 'u') (.smul 2 (.var 'a'))), .val (.num 0)],
    angs := [.val (.pi (1 / 2)), .val (.var 'β'), .val (.sub (.pi 1) (.var 'α')), .val (.var 'α'), .val (.sub (.pi 1) (.var 'β')), .val (.pi (1 / 2)), .val (.pi (1 / 2)), .val (.pi (1 / 4)), .noEdge],
    ldefs := [('c', .len 0), ('d', .len 2), ('u', .num 0), ('a', .len 6)], adefs := [('β', .ang 1), ('α', .ang 3)], printedSum := .pi 4, trueSum := .pi (15 / 4) }

def row5IX : Row :=
  { sym := "5-IX", hex := false, piece := goldberg5IX (1 / 2),
    corners := [![(-1), (1 / 2), (-1)], ![1, (-1 / 2), (-1)], ![0, 0, 0], ![(-1), (-1), (-1)], ![1, (-1), (-1)], ![0, 0, 0]], edges := [(0, 1, 2, 3), (1, 2, 0, 4), (2, 0, 1, 3), (3, 4, 0, 2), (4, 5, 1, 3), (5, 3, 0, 4), (0, 3, 1, 2), (1, 4, 0, 2), (2, 5, 2, 5)],
    lens := [.val (.var 'c'), .val (.var 'b'), .val (.var 'b'), .val (.num 2), .val (.rt 3), .val (.rt 3), .val (.sub (.num 2) (.var 'a')), .val (.var 'a'), .val (.num 0)],
    angs := [.val (.pi (1 / 2)), .val (.var 'α'), .val (.sub (.pi 1) (.var 'α')), .val (.pi (1 / 4)), .val (.pi (2 / 3)), .val (.pi (2 / 3)), .val (.pi (1 / 4)), .val (.pi (1 / 4)), .noEdge],
    ldefs := [('c', .len 0), ('b', .len 1), ('a', .len 7)], adefs := [('α', .ang 1)], printedSum := .pi (43 / 12), trueSum := .pi (43 / 12) }

def row5X : Row :=
  { sym := "5-X", hex := false, piece := goldberg5X (1 / 4),
    corners := [![(3 / 4), (5 / 4), (3 / 4)], ![(5 / 4), (3 / 4), (-3 / 4)], ![0, 0, 0], ![0, 2, 0], ![1, 1, (-1)], ![0, 0, 0]], edges := [(0, 1, 2, 3), (1, 2, 0, 4), (2, 0, 1, 3), (3, 4, 0, 2), (4, 5, 1, 3), (5, 3, 0, 4), (0, 3, 1, 2), (1, 4, 0, 2), (2, 5, 2, 5)],
    lens := [.val (.var 'c'), .val (.var 'b'), .val (.var 'b'), .val (.rt 3), .val (.rt 3), .val (.num 2), .val (.sub (.rt 3) (.var 'a')), .val (.var 'a'), .val (.num 0)],
    angs := [.val (.pi (1 / 2)), .val (.var 'α'), .val (.sub (.pi 1) (.var 'α')), .val (.pi (1 / 3)), .val (.pi (2 / 3)), .val (.pi (1 / 2)), .val (.pi (1 / 3)), .val (.pi (1 / 3)), .noEdge],
    ldefs := [('c', .len 0), ('b', .len 1), ('a', .len 7)], adefs := [('α', .ang 1)], printedSum := .pi (11 / 3), trueSum := .pi (11 / 3) }

def row5XI : Row :=
  { sym := "5-XI", hex := true, piece := goldberg5XI (1 / 2) (1 / 3),
    corners := [![0, 0, 0], ![0, (2 / 3), (2 / 3)], ![0, 0, (3 / 4)], ![1, 0, (1 / 2)], ![(1 / 2), (1 / 2), (3 / 4)], ![(2 / 3), 0, (5 / 6)]], edges := [(0, 1, 2, 3), (1, 2, 0, 4), (2, 0, 1, 3), (3, 4, 0, 5), (4, 5, 1, 3), (5, 3, 0, 4), (0, 3, 1, 2), (1, 4, 0, 2), (2, 5, 0, 1)],
    lens := [.val (.sub (.var 'c') (.var 'f')), .val (.var 'g'), .val (.smul (1 / 2) (.smul 3 (.var 'a'))), .val (.smul (1 / 2) (.var 'b')), .val (.var 'h'), .val (.var 'f'), .val (.var 'b'), .val (.var 'h'), .val (.var 'g')],
    angs := [.val (.pi (1 / 2)), .val (.var 'β'), .val (.pi (1 / 3)), .val (.sub (.pi 1) (.smul 2 (.var 'α'))), .val (.var 'γ'), .val (.pi (1 / 2)), .val (.var 'α'), .val (.sub (.pi 1) (.var 'γ')), .val (.sub (.pi 1) (.var 'β'))],
    ldefs := [('a', .smul (2 / 3) (.len 2)), ('b', .len 6), ('f', .len 5), ('c', .add (.len 0) (.len 5)), ('g', .len 1), ('h', .len 4)], adefs := [('α', .ang 6), ('β', .ang 1), ('γ', .ang 4)], printedSum := .sub (.pi (13 / 3)) (.var 'α'), trueSum := .sub (.pi (13 / 3)) (.var 'α') }

def row5XII : Row :=
  { sym := "5-XII", hex := true, piece := goldberg5XII (1 / 2) 1,
    corners := [![0, 0, 0], ![1, 0, (1 / 2)], ![0, 1, 1], ![0, 0, (5 / 2)], ![1, 0, (3 / 2)], ![0, 1, 2]], edges := [(0, 1, 2, 3), (1, 2, 0, 4), (2, 0, 1, 3), (3, 4, 0, 5), (4, 5, 1, 3), (5, 3, 0, 4), (0, 3, 1, 2), (1, 4, 0, 2), (2, 5, 0, 1)],
    lens := [.val (.var 'b'), .val (.var 'b'), .val (.var 'c'), .val (.var 'b'), .val (.var 'c'), .val (.var 'b'), .val (.add (.smul 3 (.var 'a')) (.var 'h')), .val (.var 'h'), .val (.var 'h')],
    angs := [.val (.var 'α'), .val (.sub (.pi 1) (.var 'α')), .val (.pi (1 / 2)), .val (.pi (1 / 2)), .val (.sub (.pi 1) (.var 'α')), .val (.var 'α'), .val (.pi (1 / 3)), .val (.pi (1 / 3)), .val (.pi (1 / 3))],
    ldefs := [('b', .len 0), ('c', .len 2), ('h', .len 7), ('a', .sub (.smul (1 / 3) (.len 6)) (.smul (1 / 3) (.len 7)))], adefs := [('α', .ang 0)], printedSum := .pi 4, trueSum := .pi 4 }

def row5XIII1 : Row :=
  { sym := "5-XIII-1", hex := true, piece := goldberg5XIII1 (1 / 2) 1 (1 / 3),
    corners := [![0, 0, 0], ![1, 0, (1 / 2)], ![0, 1, 1], ![0, 0, (5 / 4)], ![1, 0, (7 / 6)], ![0, 1, (4 / 3)]], edges := [(0, 1, 2, 3), (1, 2, 0, 4), (2, 0, 1, 3), (3, 4, 0, 5), (4, 5, 1, 3), (5, 3, 0, 4), (0, 3, 1, 2), (1, 4, 0, 2), (2, 5, 0, 1)],
    lens := [.val (.var 'b'), .val (.var 'b'), .val (.var 'c'), .val (.var 'f'), .val (.var 'g'), .val (.var 'f'), .val (.smul (1 / 2) (.add (.smul 3 (.var 'a')) (.var 'h'))), .val (.sub (.var 'h') (.var 'k')), .val (.var 'k')],
    angs := [.val (.var 'α'), .val (.sub (.pi 1) (.var 'α')), .val (.pi (1 / 2)), .val (.var 'β'), .val (.pi (1 / 2)), .val (.sub (.pi 1) (.var 'β')), .val (.pi (1 / 3)), .val (.pi (1 / 3)), .val (.pi (1 / 3))],
    ldefs := [('b', .len 0), ('c', .len 2), ('f', .len 3), ('g', .len 4), ('k', .len 8), ('h', .add (.len 7) (.len 8)), ('a', .sub (.sub (.smul (2 / 3) (.len 6)) (.smul (1 / 3) (.len 7))) (.smul (1 / 3) (.len 8)))], adefs := [('α', .ang 0), ('β', .ang 3)], printedSum := .pi 4, trueSum := .pi 4 }

def row5XIII0 : Row :=
  { sym := "5-XIII-0", hex := true, piece := goldberg5XIII0 (1 / 2) 1,
    corners := [![0, 0, 0], ![1, 0, (1 / 2)], ![0, 1, 1], ![0, 0, (5 / 4)], ![1, 0, (3 / 2)], ![0, 1, 1]], edges := [(0, 1, 2, 3), (1, 2, 0, 4), (2, 0, 1, 3), (3, 4, 0, 2), (4, 5, 1, 3), (5, 3, 0, 4), (0, 3, 1, 2), (1, 4, 0, 2), (2, 5, 2, 5)],
    lens := [.val (.var 'b'), .val (.var 'b'), .val (.var 'c'), .val (.var 'f'), .val (.var 'g'), .val (.var 'f'), .val (.smul (1 / 2) (.add (.smul 3 (.var 'a')) (.var 'h'))), .val (.var 'h'), .val (.num 0)],
    angs := [.val (.var 'α'), .val (.sub (.pi 1) (.var 'α')), .val (.pi (1 / 2)), .val (.var 'β'), .val (.pi (1 / 2)), .val (.sub (.pi 1) (.var 'β')), .val (.pi (1 / 3)), .val (.pi (1 / 3)), .noEdge],
    ldefs := [('b', .len 0), ('c', .len 2), ('f', .len 3), ('g', .len 4), ('h', .len 7), ('a', .sub (.smul (2 / 3) (.len 6)) (.smul (1 / 3) (.len 7)))], adefs := [('α', .ang 0), ('β', .ang 3)], printedSum := .pi (11 / 3), trueSum := .pi (11 / 3) }

def row5XIV1 : Row :=
  { sym := "5-XIV-1", hex := true, piece := goldberg5XIV1 (1 / 2) 1 (1 / 3),
    corners := [![0, 0, 0], ![1, 0, (1 / 2)], ![0, 1, (3 / 2)], ![0, 0, (7 / 3)], ![1, 0, (10 / 3)], ![0, 1, (11 / 6)]], edges := [(0, 1, 2, 3), (1, 2, 0, 4), (2, 0, 1, 3), (3, 4, 0, 5), (4, 5, 1, 3), (5, 3, 0, 4), (0, 3, 1, 2), (1, 4, 0, 2), (2, 5, 0, 1)],
    lens := [.val (.var 'a'), .val (.var 'b'), .val (.var 'c'), .val (.var 'b'), .val (.var 'c'), .val (.var 'a'), .val (.var 'g'), .val (.var 'h'), .val (.var 'f')],
    angs := [.val (.var 'α'), .val (.var 'β'), .val (.var 'γ'), .val (.sub (.pi 1) (.var 'β')), .val (.sub (.pi 1) (.var 'γ')), .val (.sub (.pi 1) (.var 'α')), .val (.pi (1 / 3)), .val (.pi (1 / 3)), .val (.pi (1 / 3))],
    ldefs := [('a', .len 0), ('b', .len 1), ('c', .len 2), ('g', .len 6), ('h', .len 7), ('f', .len 8)], adefs := [('α', .ang 0), ('β', .ang 1), ('γ', .ang 2)], printedSum := .pi 4, trueSum := .pi 4 }

def row5XIV0 : Row :=
  { sym := "5-XIV-0", hex := true, piece := goldberg5XIV0 (1 / 2) 1,
    corners := [![0, 0, 0], ![1, 0, (1 / 2)], ![0, 1, (3 / 2)], ![0, 0, 2], ![1, 0, 3], ![0, 1, (3 / 2)]], edges := [(0, 1, 2, 3), (1, 2, 0, 4), (2, 0, 1, 3), (3, 4, 0, 2), (4, 5, 1, 3), (5, 3, 0, 4), (0, 3, 1, 2), (1, 4, 0, 2), (2, 5, 2, 5)],
    lens := [.val (.var 'a'), .val (.var 'b'), .val (.var 'c'), .val (.var 'b'), .val (.var 'c'), .val (.var 'a'), .val (.var 'g'), .val (.var 'h'), .val (.num 0)],
    angs := [.val (.var 'α'), .val (.var 'β'), .val (.var 'γ'), .val (.sub (.pi 1) (.var 'β')), .val (.sub (.pi 1) (.var 'γ')), .val (.sub (.pi 1) (.var 'α')), .val (.pi (1 / 3)), .val (.pi (1 / 3)), .noEdge],
    ldefs := [('a', .len 0), ('b', .len 1), ('c', .len 2), ('g', .len 6), ('h', .len 7)], adefs := [('α', .ang 0), ('β', .ang 1), ('γ', .ang 2)], printedSum := .pi (11 / 3), trueSum := .pi (11 / 3) }

/-- the nineteen rows of Goldberg's Table II (1972 parts 1 and 2, 1974 part 3) -/
def goldbergTable : List Row :=
  [row5I, row5II1, row5II0, row5III, row5IV, row5V, row5VI1,
   row5VI0, row5VII, row5VIII1, row5VIII0, row5IX, row5X, row5XI,
   row5XII, row5XIII1, row5XIII0, row5XIV1, row5XIV0]

/-- the cells that disagree with Goldberg's construction (Table 3 of paper #129): symbol, `(true, e)` the length and `(false, e)` the angle of column `e` -/
def goldbergDisagreements : List (String × Bool × ℕ) :=
  [("5-I", false, 2), ("5-II-1", true, 3), ("5-II-1", true, 5), ("5-II-1", false, 3),
   ("5-II-1", false, 4), ("5-II-0", true, 3), ("5-II-0", true, 5), ("5-II-0", false, 3),
   ("5-II-0", false, 4), ("5-III", false, 1), ("5-III", false, 3), ("5-VI-1", true, 3),
   ("5-VI-1", true, 4), ("5-VI-1", true, 5), ("5-VI-0", true, 0), ("5-VI-0", true, 2),
   ("5-VI-0", true, 3), ("5-VI-0", true, 4), ("5-VI-0", true, 5), ("5-VIII-1", false, 0),
   ("5-VIII-1", false, 5), ("5-VIII-0", false, 0), ("5-VIII-0", false, 5), ("5-XII", true, 3),
   ("5-XII", true, 4)]

/-- **Goldberg's counts** (Table 4 of paper #129, "Region checked"): entry, piece at the representative, Goldberg's `n` (or `p`), and the region he names -/
def goldbergRegions : List (String × Set Space × ℕ × Set Space) :=
  [("5-I", goldberg5I 4 1 3 1 1 3, 2,
    parReg !₂[0, 0, 0] !₂[1, 3, 0] !₂[1, 1, 3] !₂[4, 0, 0]),
   ("5-II-1", goldberg5II1 2 1 (1 / 4) (3 / 2), 4,
    parReg !₂[-2, 0, -(1 / 2)] !₂[2, -1, 1 / 2] !₂[2, 1, 1 / 2] !₂[0, 0, 6]),
   ("5-II-0", goldberg5II0 2 1 (1 / 4), 4,
    parReg !₂[-2, 0, -(1 / 2)] !₂[2, -1, 1 / 2] !₂[2, 1, 1 / 2] !₂[0, 0, 2]),
   ("5-III", goldberg5III 3 1, 6,
    parReg !₂[0, 0, 0] !₂[1, 3, 1] !₂[1, 1, 3] !₂[3, 1, 1]),
   ("5-IV", goldberg5IV 3 1, 3,
    parReg !₂[0, 0, 0] !₂[1, 3, 1] !₂[1, 1, 3] !₂[3, 1, 1]),
   ("5-VIII-1", goldberg5VIII1 1 (1 / 2) 4, 8,
    parReg !₂[0, 0, 0] !₂[1 / 2, 0, 1] !₂[7, 0, 0] !₂[0, 1, 0]),
   ("5-VIII-0", goldberg5VIII0 1 (1 / 2), 8,
    parReg !₂[0, 0, 0] !₂[1 / 2, 0, 1] !₂[2, 0, 0] !₂[0, 1, 0]),
   ("5-IX", goldberg5IX (1 / 2), 12,
    parReg !₂[-1, -1, -1] !₂[0, 2, 0] !₂[0, 0, 2] !₂[2, 0, 0]),
   ("5-X", goldberg5X (1 / 4), 6,
    parReg !₂[0, 0, 0] !₂[1, -1, 1] !₂[1, 1, -1] !₂[-1, 1, 1]),
   ("5-XI", goldberg5XI (1 / 2) (1 / 3), 6,
    triPrism !₂[0, 0, 0] !₂[1, 0, 1 / 2] !₂[1 / 2, √3 / 2, 1] !₂[0, 0, 3 / 2]),
   ("5-XII", goldberg5XII (1 / 2) 1, 3,
    triPrism !₂[0, 0, 0] !₂[1, 0, 1 / 2] !₂[1 / 2, √3 / 2, 1] !₂[0, 0, 9 / 2]),
   ("5-XIII-1", goldberg5XIII1 (1 / 2) 1 (1 / 3), 6,
    triPrism !₂[0, 0, 0] !₂[1, 0, 1 / 2] !₂[1 / 2, √3 / 2, 1] !₂[0, 0, 9 / 2]),
   ("5-XIII-0", goldberg5XIII0 (1 / 2) 1, 6,
    triPrism !₂[0, 0, 0] !₂[1, 0, 1 / 2] !₂[1 / 2, √3 / 2, 1] !₂[0, 0, 9 / 2]),
   ("5-XIV-1", goldberg5XIV1 (1 / 2) 1 (1 / 3), 3,
    triPrism !₂[0, 0, 0] !₂[1, 0, 1 / 2] !₂[1 / 2, √3 / 2, 3 / 2] !₂[0, 0, 11 / 2]),
   ("5-XIV-0", goldberg5XIV0 (1 / 2) 1, 3,
    triPrism !₂[0, 0, 0] !₂[1, 0, 1 / 2] !₂[1 / 2, √3 / 2, 3 / 2] !₂[0, 0, 9 / 2])]

end GoldbergRevisited

/-! ## The Dehn invariant (paper #129, Proposition 4)

`DehnCanon.dehnSet P`, in `ℝ ⊗[ℚ] (ℝ / ℚπ)`: the sum over the angle classes `θ` of (length of the set of edge points
of `P` with dihedral angle class `θ`) `⊗ θ`. The definitions are those of DICTO's entry on Hilbert's third problem
(dehn-canon-lean, PALOMAR-2026-11-20-000003), each copied unchanged; there `dehnSet_eq_edge_sum` proves that for a convex
polytope with interior points this is the classical sum over the edges of length `⊗` dihedral angle. -/

namespace DehnCanon
section
open Real TensorProduct
/-- The rational multiples of π, a ℚ-subspace of ℝ. -/ noncomputable def ratPi : Submodule ℚ ℝ := Submodule.span ℚ {π}
/-- Angles modulo rational multiples of π. -/ abbrev Angle := ℝ ⧸ ratPi
/-- Where Dehn invariants live. -/ abbrev DehnSpace := ℝ ⊗[ℚ] Angle
end
section
open scoped RealInnerProductSpace
open Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- The solution set of a system of linear inequalities `⟪a i, x⟫ ≤ b i`. -/ def sol {ι : Type} (a : ι → E) (b : ι → ℝ) : Set E := {x | ∀ i, ⟪a i, x⟫ ≤ b i}
/-- A convex polytope: a bounded intersection of finitely many closed half-spaces. -/ def IsPoly (P : Set E) : Prop :=
  Bornology.IsBounded P ∧ ∃ (ι : Type) (_ : Fintype ι) (a : ι → E) (b : ι → ℝ), P = sol a b
end
section
open scoped RealInnerProductSpace
open Set MeasureTheory Module TensorProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
/-- The cone of directions that stay in `P` near the point `x` of `P` (empty when `x ∉ P`). -/ def tcone (P : Set E) (x : E) : Set E := {v | x ∈ P ∧ ∃ t : ℝ, 0 < t ∧ x + t • v ∈ P}
/-- The span of the directions `v` of a cone for which `-v` is in the cone too. -/ def linSpace (T : Set E) : Submodule ℝ E := Submodule.span ℝ {v | v ∈ T ∧ -v ∈ T}
/-- The part of the cone `T` inside the open unit disc of the space perpendicular to `K`. -/ def wedgeSet (T : Set E) (K : Submodule ℝ E) : Set Kᗮ := {w | (w : E) ∈ T ∧ ‖w‖ < 1}
/-- The angle of the cone `T` around the line `K`: 2π × area(T ∩ unit disc of Kᗮ) / area(unit disc of Kᗮ). -/ noncomputable def wedgeAngle (T : Set E) (K : Submodule ℝ E) : ℝ :=
  2 * Real.pi * ((volume (wedgeSet T K)).toReal / (volume (Metric.ball (0 : Kᗮ) 1)).toReal)
/-- The angle class in ℝ/ℚπ of a cone: its angle around `linSpace` when that is a line, else 0. -/ noncomputable def theta (T : Set E) : Angle :=
  if finrank ℝ (linSpace T) = 1 then Submodule.Quotient.mk (wedgeAngle T (linSpace T)) else 0
/-- The dihedral angle class of the set `P` at the point `x` (0 unless `x` is an edge point). -/ noncomputable def edgeAngle (P : Set E) (x : E) : Angle := theta (tcone P x)
/-- **The Dehn invariant of a set**, in ℝ ⊗[ℚ] (ℝ/ℚπ): Σ over angle classes θ of length{edge points with class θ} ⊗ θ. -/ noncomputable def dehnSet (P : Set E) : DehnSpace :=
  ∑ᶠ θ : Angle, (μH[1] {x | edgeAngle P x = θ}).toReal ⊗ₜ[ℚ] θ
end
end DehnCanon

namespace GoldbergRevisited
open Set

/-- **`P` is achiral**: some isometry of determinant `-1` (a reflection, possibly composed with a motion) maps `P`
onto itself; a piece that is not achiral is chiral -/
def Achiral (P : Set Space) : Prop :=
  ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧ σ '' P = P

-- END DEFINITIONS

/-- **the centre pyramid of the cube tiles space by isometric copies** -/
theorem cubePyramid_fillsSpace : FillsSpace cubePyramid := by sorry

/-- **six copies and their `ℤ³` translates**: six isometries `g k` such that the copies `g k` followed by the
integer translations tile space -/
theorem cubePyramid_tiles_Z3 :
    ∃ g : Fin 6 → Space ≃ᵃⁱ[ℝ] Space,
      IsTiling cubePyramid (fun p : Fin 6 × (Fin 3 → ℤ) => (g p.1).trans (intShift p.2)) := by sorry

/-! ## Goldberg's families 5-II-0 and 5-III: every member tiles space -/

/-- **every member of Goldberg's 5-II-0 (trapezoidal pyramid) tiles space by isometric copies**: all rhombus
half-diagonals `p, q > 0` and all slopes `s > 0` -/
theorem goldberg5II0_fillsSpace (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    FillsSpace (goldberg5II0 p q s) := by sorry

/-- **5-II-0, a periodic tiling**: there are four placed copies `g k` (placements existential) such that, followed by the translations of the lattice with basis
`(p, -q, 0)`, `(p, q, 0)`, `(0, 0, 4 s p)`, they tile space -/
theorem goldberg5II0_tiles_lattice (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    ∃ g : Fin 4 → Space ≃ᵃⁱ[ℝ] Space,
      IsTiling (goldberg5II0 p q s) (fun i : Fin 4 × (Fin 3 → ℤ) => (g i.1).trans
        (AffineIsometryEquiv.constVAdd ℝ Space
          ((i.2 0 : ℝ) • !₂[p, -q, 0] + (i.2 1 : ℝ) • !₂[p, q, 0] + (i.2 2 : ℝ) • !₂[0, 0, 4 * (s * p)]))) := by sorry

/-- **the member of 5-II-0 with rhombus angle 120 degrees** (`q / p = √3`, slope `√2/2`) tiles space -/
theorem goldberg5II0_rhombus120_fillsSpace : FillsSpace (goldberg5II0 (√3 / 6) (1 / 2) (√2 / 2)) := by sorry

/-- **the TRD trapezoid pyramid is congruent to that member and tiles space** -/
theorem trdTrapezoidPyramid_congruent :
    ∃ g : Space ≃ᵃⁱ[ℝ] Space, g '' goldberg5II0 (√3 / 6) (1 / 2) (√2 / 2) = trdTrapezoidPyramid := by sorry

theorem trdTrapezoidPyramid_fillsSpace : FillsSpace trdTrapezoidPyramid := by sorry

/-- **every member of Goldberg's 5-III (rhombic pyramid) tiles space by isometric copies**: the centre pyramid on a
face of every non-degenerate rhombohedron with threefold symmetry about a body diagonal (trigonal; edges `(r, s, s)`,
`(s, r, s)`, `(s, s, r)`, `r ≠ s`, `r + 2 s ≠ 0`) -/
theorem goldberg5III_fillsSpace (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    FillsSpace (goldberg5III r s) := by sorry

/-- **5-III, a periodic tiling**: there are six placed copies `g k` (placements existential) such that, followed by the
translations of the lattice spanned by the rhombohedron edges `(r, s, s)`, `(s, r, s)`, `(s, s, r)`, they tile space -/
theorem goldberg5III_tiles_lattice (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    ∃ g : Fin 6 → Space ≃ᵃⁱ[ℝ] Space,
      IsTiling (goldberg5III r s) (fun i : Fin 6 × (Fin 3 → ℤ) => (g i.1).trans
        (AffineIsometryEquiv.constVAdd ℝ Space
          ((i.2 0 : ℝ) • !₂[r, s, s] + (i.2 1 : ℝ) • !₂[s, r, s] + (i.2 2 : ℝ) • !₂[s, s, r]))) := by sorry

/-- **the cube's centre pyramid is the member `r = 1, s = 0` of 5-III** -/
theorem goldberg5III_one_zero : goldberg5III 1 0 = cubePyramid := by sorry

/-! ## Goldberg's 5-IV (every member), 5-V, 5-VI-0, 5-VII -/

/-- **every member of Goldberg's 5-IV (rhombic pyramid, one third of a rhombohedron) fills space**: one third of
every non-degenerate rhombohedron with threefold symmetry about a body diagonal (trigonal; edges `(r, s, s)`,
`(s, r, s)`, `(s, s, r)`, `r ≠ s`, `r + 2 s ≠ 0`) -/
theorem goldberg5IV_fillsSpace (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    FillsSpace (goldberg5IV r s) := by sorry

/-- **5-IV, a periodic tiling**: there are three placed copies `g k` (placements existential) such that, followed by the
translations of the lattice spanned by the rhombohedron edges `(r, s, s)`, `(s, r, s)`, `(s, s, r)`, they tile space -/
theorem goldberg5IV_tiles_lattice (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    ∃ g : Fin 3 → Space ≃ᵃⁱ[ℝ] Space,
      IsTiling (goldberg5IV r s) (fun i : Fin 3 × (Fin 3 → ℤ) => (g i.1).trans
        (AffineIsometryEquiv.constVAdd ℝ Space
          ((i.2 0 : ℝ) • !₂[r, s, s] + (i.2 1 : ℝ) • !₂[s, r, s] + (i.2 2 : ℝ) • !₂[s, s, r]))) := by sorry

/-- **Goldberg's 5-V (half of the regular sphenoid) fills space** -/
theorem goldberg5V_fillsSpace : FillsSpace goldberg5V := by sorry

/-- **Goldberg's 5-VI-0 (half of 5-V by a plane through its 2-fold axis) fills space** -/
theorem goldberg5VI0_fillsSpace : FillsSpace goldberg5VI0 := by sorry

/-- **Goldberg's 5-VII (half of 5-V by its mirror plane) fills space** -/
theorem goldberg5VII_fillsSpace : FillsSpace goldberg5VII := by sorry

/-! ## The remaining pentahedra of Goldberg's table: every member fills space -/

/-- **Goldberg's 5-I: every triangular prism fills space** -/
theorem goldberg5I_fillsSpace (b₁ c₁ c₂ d₁ d₂ d₃ : ℝ) (hb : b₁ ≠ 0) (hc : c₂ ≠ 0) (hd : d₃ ≠ 0) :
    FillsSpace (goldberg5I b₁ c₁ c₂ d₁ d₂ d₃) := by sorry

/-- **every member of Goldberg's 5-II-1 (truncated prism) fills space**: `p, q, s > 0`, `s p < h₀` -/
theorem goldberg5II1_fillsSpace (p q s h₀ : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hu : s * p < h₀) :
    FillsSpace (goldberg5II1 p q s h₀) := by sorry

/-- **every member of Goldberg's 5-VI-1 (truncated prism) fills space**: `0 < k < 1` -/
theorem goldberg5VI1_fillsSpace (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1) : FillsSpace (goldberg5VI1 k) := by sorry

/-- **every member of Goldberg's 5-VIII-1 (truncated prism) fills space**: `h, c > 0`, `3 h c < W` -/
theorem goldberg5VIII1_fillsSpace (h c W : ℝ) (hh : 0 < h) (hc : 0 < c) (hW : 3 * (h * c) < W) :
    FillsSpace (goldberg5VIII1 h c W) := by sorry

/-- **every member of Goldberg's 5-VIII-0 (trapezoidal pyramid) fills space**: `h, c > 0` -/
theorem goldberg5VIII0_fillsSpace (h c : ℝ) (hh : 0 < h) (hc : 0 < c) : FillsSpace (goldberg5VIII0 h c) := by sorry

/-- **every member of Goldberg's 5-IX (trapezoidal pyramid) fills space**: `0 < a < 2` -/
theorem goldberg5IX_fillsSpace (a : ℝ) (ha0 : 0 < a) (ha2 : a < 2) : FillsSpace (goldberg5IX a) := by sorry

/-- **every member of Goldberg's 5-X (trapezoidal pyramid) fills space**: `0 < t < 1` -/
theorem goldberg5X_fillsSpace (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) : FillsSpace (goldberg5X t) := by sorry

/-- **every member of Goldberg's 5-XI (truncated pyramid) fills space**: `a > 0`, `0 < l < 1` -/
theorem goldberg5XI_fillsSpace (a l : ℝ) (ha : 0 < a) (hl0 : 0 < l) (hl1 : l < 1) :
    FillsSpace (goldberg5XI a l) := by sorry

/-- **every member of Goldberg's 5-XII (truncated prism) fills space**: `a, h > 0` -/
theorem goldberg5XII_fillsSpace (a h : ℝ) (ha : 0 < a) (hh : 0 < h) : FillsSpace (goldberg5XII a h) := by sorry

/-- **every member of Goldberg's 5-XIII-1 (truncated prism) fills space**: `a, h > 0`, `0 < k < h` -/
theorem goldberg5XIII1_fillsSpace (a h k : ℝ) (ha : 0 < a) (hh : 0 < h) (hk0 : 0 < k) (hkh : k < h) :
    FillsSpace (goldberg5XIII1 a h k) := by sorry

/-- **every member of Goldberg's 5-XIII-0 (trapezoidal pyramid) fills space**: `a, h > 0` -/
theorem goldberg5XIII0_fillsSpace (a h : ℝ) (ha : 0 < a) (hh : 0 < h) : FillsSpace (goldberg5XIII0 a h) := by sorry

/-- **every member of Goldberg's 5-XIV-1 (truncated prism) fills space**: `p, q, f > 0` -/
theorem goldberg5XIV1_fillsSpace (p q f : ℝ) (hp : 0 < p) (hq : 0 < q) (hf : 0 < f) :
    FillsSpace (goldberg5XIV1 p q f) := by sorry

/-- **every member of Goldberg's 5-XIV-0 (trapezoidal pyramid) fills space**: `p, q > 0` -/
theorem goldberg5XIV0_fillsSpace (p q : ℝ) (hp : 0 < p) (hq : 0 < q) : FillsSpace (goldberg5XIV0 p q) := by sorry

/-! ## Proposition 4 (paper #129): Goldberg's pentahedra by directly congruent copies -/

/-- **5-I, the representative of Table 4** (base `0, (4, 0, 0), (1, 3, 0)`, lateral edge `(1, 1, 3)`) fills space by directly congruent copies -/
theorem goldberg5I_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5I 4 1 3 1 1 3) := by sorry

/-- **every member of 5-II-1 fills space by directly congruent copies**: `p, q, s > 0`, `s p < h₀` -/
theorem goldberg5II1_fillsSpaceDirect (p q s h₀ : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hu : s * p < h₀) :
    FillsSpaceDirect (goldberg5II1 p q s h₀) := by sorry

/-- **every member of 5-II-0 fills space by directly congruent copies**: `p, q, s > 0` -/
theorem goldberg5II0_fillsSpaceDirect (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    FillsSpaceDirect (goldberg5II0 p q s) := by sorry

/-- **every member of 5-III fills space by directly congruent copies**: `r ≠ s`, `r + 2 s ≠ 0` -/
theorem goldberg5III_fillsSpaceDirect (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    FillsSpaceDirect (goldberg5III r s) := by sorry

/-- **every member of 5-IV fills space by directly congruent copies**: `r ≠ s`, `r + 2 s ≠ 0` -/
theorem goldberg5IV_fillsSpaceDirect (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    FillsSpaceDirect (goldberg5IV r s) := by sorry

/-- **5-V fills space by directly congruent copies** -/
theorem goldberg5V_fillsSpaceDirect : FillsSpaceDirect goldberg5V := by sorry

/-- **every member of 5-VI-1 fills space by directly congruent copies**: `0 < k < 1` -/
theorem goldberg5VI1_fillsSpaceDirect (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1) : FillsSpaceDirect (goldberg5VI1 k) := by sorry

/-- **5-VI-0 fills space by directly congruent copies** -/
theorem goldberg5VI0_fillsSpaceDirect : FillsSpaceDirect goldberg5VI0 := by sorry

/-- **5-VII fills space by directly congruent copies** -/
theorem goldberg5VII_fillsSpaceDirect : FillsSpaceDirect goldberg5VII := by sorry

/-- **5-VIII-1, the representative of Table 4** (`h, cot θ, W = 1, 1/2, 4`) fills space by directly congruent copies -/
theorem goldberg5VIII1_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5VIII1 1 (1 / 2) 4) := by sorry

/-- **5-VIII-0, the representative of Table 4** (`h, cot θ = 1, 1/2`) fills space by directly congruent copies -/
theorem goldberg5VIII0_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5VIII0 1 (1 / 2)) := by sorry

/-- **every member of 5-IX fills space by directly congruent copies**: `0 < a < 2` -/
theorem goldberg5IX_fillsSpaceDirect (a : ℝ) (ha0 : 0 < a) (ha2 : a < 2) : FillsSpaceDirect (goldberg5IX a) := by sorry

/-- **every member of 5-X fills space by directly congruent copies**: `0 < t < 1` -/
theorem goldberg5X_fillsSpaceDirect (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) : FillsSpaceDirect (goldberg5X t) := by sorry

/-- **5-XI, the representative of Table 4** (`a, λ = 1/2, 1/3`) fills space by directly congruent copies -/
theorem goldberg5XI_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5XI (1 / 2) (1 / 3)) := by sorry

/-- **5-XII, the representative of Table 4** (`a, h = 1/2, 1`) fills space by directly congruent copies -/
theorem goldberg5XII_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5XII (1 / 2) 1) := by sorry

/-- **5-XIII-1, the representative of Table 4** (`a, h, k = 1/2, 1, 1/3`) fills space by directly congruent copies -/
theorem goldberg5XIII1_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5XIII1 (1 / 2) 1 (1 / 3)) := by sorry

/-- **5-XIII-0, the representative of Table 4** (`a, h = 1/2, 1`) fills space by directly congruent copies -/
theorem goldberg5XIII0_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5XIII0 (1 / 2) 1) := by sorry

/-- **5-XIV-1, the representative of Table 4** (`p, q, f = 1/2, 1, 1/3`) fills space by directly congruent copies -/
theorem goldberg5XIV1_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5XIV1 (1 / 2) 1 (1 / 3)) := by sorry

/-- **5-XIV-0, the representative of Table 4** (`p, q = 1/2, 1`) fills space by directly congruent copies -/
theorem goldberg5XIV0_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5XIV0 (1 / 2) 1) := by sorry

/-! ## Proposition 4 (paper #129): the six achiral pieces (a reflection maps the piece onto itself) -/

/-- **every member of 5-II-1 is achiral**: an isometry of determinant `-1` maps it onto itself -/
theorem goldberg5II1_achiral (p q s h₀ : ℝ) :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5II1 p q s h₀ = goldberg5II1 p q s h₀ := by sorry

/-- **every member of 5-II-0 is achiral** -/
theorem goldberg5II0_achiral (p q s : ℝ) :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5II0 p q s = goldberg5II0 p q s := by sorry

/-- **every member of 5-III is achiral** -/
theorem goldberg5III_achiral (r s : ℝ) :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5III r s = goldberg5III r s := by sorry

/-- **every member of 5-IV is achiral** -/
theorem goldberg5IV_achiral (r s : ℝ) :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5IV r s = goldberg5IV r s := by sorry

/-- **5-V is achiral** -/
theorem goldberg5V_achiral :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5V = goldberg5V := by sorry

/-- **5-VII is achiral** -/
theorem goldberg5VII_achiral :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5VII = goldberg5VII := by sorry

/-- **5-I at the representative `B, C = (4, 0, 0), (1, 3, 0)`, lateral edge `(1, 1, 3)`, is chiral** -/
theorem goldberg5I_chiral_rep :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5I 4 1 3 1 1 3 = goldberg5I 4 1 3 1 1 3 := by sorry

/-- **5-VI-0 is chiral** -/
theorem goldberg5VI0_chiral :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5VI0 = goldberg5VI0 := by sorry

/-- **5-VIII-1 at `h, cot θ, W = 1, 1/2, 4` is chiral** -/
theorem goldberg5VIII1_chiral_rep :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5VIII1 1 (1 / 2) 4 = goldberg5VIII1 1 (1 / 2) 4 := by sorry

/-- **5-XI at `a, λ = 1/2, 1/3` is chiral** -/
theorem goldberg5XI_chiral_rep :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5XI (1 / 2) (1 / 3) = goldberg5XI (1 / 2) (1 / 3) := by sorry

/-- **5-XII at `a, h = 1/2, 1` is chiral** -/
theorem goldberg5XII_chiral_rep :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5XII (1 / 2) 1 = goldberg5XII (1 / 2) 1 := by sorry

/-- **5-XIII-1 at `a, h, k = 1/2, 1, 1/3` is chiral** -/
theorem goldberg5XIII1_chiral_rep :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5XIII1 (1 / 2) 1 (1 / 3) = goldberg5XIII1 (1 / 2) 1 (1 / 3) := by sorry

/-- **5-XIII-0 at `a, h = 1/2, 1` is chiral** -/
theorem goldberg5XIII0_chiral_rep :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5XIII0 (1 / 2) 1 = goldberg5XIII0 (1 / 2) 1 := by sorry

/-- **5-XIV-1 at `p, q, f = 1/2, 1, 1/3` is chiral** -/
theorem goldberg5XIV1_chiral_rep :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5XIV1 (1 / 2) 1 (1 / 3) = goldberg5XIV1 (1 / 2) 1 (1 / 3) := by sorry

/-- **5-XIV-0 at `p, q = 1/2, 1` is chiral** -/
theorem goldberg5XIV0_chiral_rep :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5XIV0 (1 / 2) 1 = goldberg5XIV0 (1 / 2) 1 := by sorry

/-- **every member of 5-VI-1 is chiral** -/
theorem goldberg5VI1_chiral (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1) :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5VI1 k = goldberg5VI1 k := by sorry

/-- **every member of 5-IX except `a = 1` is chiral** -/
theorem goldberg5IX_chiral (a : ℝ) (ha0 : 0 < a) (ha2 : a < 2) (ha1 : a ≠ 1) :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5IX a = goldberg5IX a := by sorry

/-- **every member of 5-X is chiral** -/
theorem goldberg5X_chiral (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5X t = goldberg5X t := by sorry

/-- **every member of 5-VIII-0 is chiral** -/
theorem goldberg5VIII0_chiral (h c : ℝ) (hh : 0 < h) (hc : 0 < c) :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5VIII0 h c = goldberg5VIII0 h c := by sorry

/-- **5-IX at `a = 1` is achiral (the mirror `x = 0`)** -/
theorem goldberg5IX_one_achiral :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5IX 1 = goldberg5IX 1 := by sorry

/-- **every right prism of 5-I (lateral edge `(0, 0, d₃)`) is achiral** -/
theorem goldberg5I_right_achiral (b₁ c₁ c₂ d₃ : ℝ) :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5I b₁ c₁ c₂ 0 0 d₃ = goldberg5I b₁ c₁ c₂ 0 0 d₃ := by sorry

/-- **5-XIII-0 at `a, h = √2/4, 3√2/4` is achiral** -/
theorem goldberg5XIII0_achiral_member :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5XIII0 (√2 / 4) (3 * √2 / 4) = goldberg5XIII0 (√2 / 4) (3 * √2 / 4) := by sorry

/-- **5-XIV-0 at `p = q = √2/4` is achiral (the same solid as the member of 5-XIII-0)** -/
theorem goldberg5XIV0_achiral_member :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5XIV0 (√2 / 4) (√2 / 4) = goldberg5XIV0 (√2 / 4) (√2 / 4) := by sorry

/-! ## Theorem 2 of paper #129: Goldberg's Table II against his construction; his counts n and p -/

/-- **Theorem 2 (the rows are Goldberg's pieces)**: the corners of each row of `goldbergTable` span the piece of
Goldberg's construction at the representative of Table 4 -/
theorem goldbergTable_pieces :
    ∀ r ∈ goldbergTable, convexHull ℝ {z | ∃ v ∈ r.corners, z = framePt r.hex v} = r.piece := by sorry

/-- every column of a row with an angle cell is an edge of the piece, with the two facets named in the row -/
theorem goldbergTable_edges :
    ∀ r ∈ goldbergTable, ∀ e < r.angs.length, r.isEdge e = true →
      IsEdgeOf r.piece (r.pt (r.edge e).1) (r.pt (r.edge e).2.1) (r.pt (r.edge e).2.2.1) (r.pt (r.edge e).2.2.2) := by sorry

/-- **Theorem 2 (the cells)**: every printed cell of Goldberg's Table II (lengths, angles and dashes) holds at his
construction exactly when it is not one of the cells of `goldbergDisagreements` -/
theorem goldbergTable_cells :
    ∀ r ∈ goldbergTable, ∀ c ∈ r.cells, (r.holds c ↔ (r.sym, c) ∉ goldbergDisagreements) := by sorry

/-- 334 printed cells, 25 disagreements, each of them a printed cell -/
theorem goldbergTable_counts :
    (goldbergTable.map fun r => r.cells.length).sum = 334 ∧ goldbergDisagreements.length = 25 ∧
      (goldbergTable.map fun r => (r.cells.filter fun c => (r.sym, c) ∈ goldbergDisagreements).length).sum = 25 := by sorry

/-- **the angle sums**: the true sum of each row; the printed sum is right except for 5-VIII-0; the printed cells add
up to the printed sum except for 5-I and 5-VIII-0 -/
theorem goldbergTable_sums :
    ∀ r ∈ goldbergTable, r.angleSum = r.trueSum.eval r.adefs r.ang ∧
      (r.angleSum = r.printedSum.eval r.adefs r.ang ↔ r.sym ≠ "5-VIII-0") ∧
      (r.rowSum = r.printedSum.eval r.adefs r.ang ↔ r.sym ∉ ["5-I", "5-VIII-0"]) := by sorry

/-- **5-VIII-0**: the dihedral angles add up to `45π/12`, not the printed `48π/12` -/
theorem goldberg5VIII0_angleSum :
    row5VIII0.angleSum = 45 * Real.pi / 12 ∧ row5VIII0.angleSum ≠ 48 * Real.pi / 12 := by sorry

/-- **5-VI-0**: the three uncertain length cells, read with the radical restored (`√3/2`, `√3/2`, `√2`), are the
lengths of the construction; read as `3/2`, `3/2`, `2` they are not -/
theorem goldberg5VI0_radicals :
    (row5VI0.len 0 = √3 / 2 ∧ row5VI0.len 2 = √3 / 2 ∧ row5VI0.len 4 = √2) ∧
      (row5VI0.len 0 ≠ 3 / 2 ∧ row5VI0.len 2 ≠ 3 / 2 ∧ row5VI0.len 4 ≠ 2) := by sorry

/-- **5-I, every member**: the dihedral angles at the three lateral edges add up to `π` (the printed cell
`π - ξ - η` of the edge `CF`) -/
theorem goldberg5I_lateral (b₁ c₁ c₂ d₁ d₂ d₃ : ℝ) (hb : b₁ ≠ 0) (hd : d₃ ≠ 0) :
    dihedral !₂[0, 0, 0] !₂[d₁, d₂, d₃] !₂[b₁, 0, 0] !₂[c₁, c₂, 0] +
      dihedral !₂[b₁, 0, 0] !₂[b₁ + d₁, d₂, d₃] !₂[0, 0, 0] !₂[c₁, c₂, 0] +
      dihedral !₂[c₁, c₂, 0] !₂[c₁ + d₁, c₂ + d₂, d₃] !₂[0, 0, 0] !₂[b₁, 0, 0] = Real.pi := by sorry

/-- **Goldberg's counts n and p**: each region of `goldbergRegions` is made up exactly of that number of copies of the
piece, with pairwise disjoint interiors -/
theorem goldbergRegions_filled :
    ∀ x ∈ goldbergRegions, FilledBy x.2.1 x.2.2.1 x.2.2.2 := by sorry

open DehnCanon (dehnSet IsPoly)

/-- **a convex polytope with a lattice-periodic tiling of space by congruent copies has Dehn invariant zero**: the copies
are `G (k, x)`, `k < m`, `x` an integer vector, `G (k, x)` being `G (k, 0)` moved by `∑ x r • v r`; `d`: the dual vectors -/
theorem periodicTiling_dehnSet (v d : Fin 3 → Space) (hvd : ∀ r s, inner ℝ (d r) (v s) = if r = s then (1 : ℝ) else 0)
    {m : ℕ} {P : Set Space} (hP : IsPoly P) (G : Fin m × (Fin 3 → ℤ) → Space ≃ᵃⁱ[ℝ] Space)
    (hG : ∀ k x z, G (k, x) z = (∑ r, (x r : ℝ) • v r) + G (k, 0) z) (ht : IsTiling P G) : dehnSet P = 0 := by sorry

/-- **Proposition 4 (paper #129), Dehn invariants**: every member of each of the nineteen entries has Dehn invariant
zero, in the ranges of the fills-space theorems or wider ones -/
theorem goldbergPentahedra_dehnSet :
    (∀ b₁ c₁ c₂ d₁ d₂ d₃ : ℝ, b₁ ≠ 0 → c₂ ≠ 0 → d₃ ≠ 0 → dehnSet (goldberg5I b₁ c₁ c₂ d₁ d₂ d₃) = 0) ∧
    (∀ p q s h₀ : ℝ, p ≠ 0 → q ≠ 0 → 0 ≤ s * p → s * p ≤ h₀ → 0 < h₀ → dehnSet (goldberg5II1 p q s h₀) = 0) ∧
    (∀ p q s : ℝ, 0 < p → 0 < q → 0 < s → dehnSet (goldberg5II0 p q s) = 0) ∧
    (∀ r s : ℝ, r ≠ s → r + 2 * s ≠ 0 → dehnSet (goldberg5III r s) = 0) ∧ (∀ r s : ℝ, r ≠ s → r + 2 * s ≠ 0 → dehnSet (goldberg5IV r s) = 0) ∧
    dehnSet goldberg5V = 0 ∧ (∀ k : ℝ, -1 ≤ k → k ≤ 1 → dehnSet (goldberg5VI1 k) = 0) ∧ dehnSet goldberg5VI0 = 0 ∧ dehnSet goldberg5VII = 0 ∧
    (∀ h c W : ℝ, 0 < h → 0 < c → 3 * (h * c) < W → dehnSet (goldberg5VIII1 h c W) = 0) ∧ (∀ h c : ℝ, 0 < h → 0 < c → dehnSet (goldberg5VIII0 h c) = 0) ∧
    (∀ a : ℝ, 0 ≤ a → a ≤ 2 → dehnSet (goldberg5IX a) = 0) ∧ (∀ t : ℝ, 0 ≤ t → t ≤ 1 → dehnSet (goldberg5X t) = 0) ∧
    (∀ a l : ℝ, 0 < a → 0 < l → l < 1 → dehnSet (goldberg5XI a l) = 0) ∧ (∀ a h : ℝ, 0 ≤ a → 0 ≤ h → 0 < a + h → dehnSet (goldberg5XII a h) = 0) ∧
    (∀ a h k : ℝ, 0 ≤ a → 0 ≤ h → 0 < a + h → 0 ≤ k → k ≤ h → dehnSet (goldberg5XIII1 a h k) = 0) ∧
    (∀ a h : ℝ, 0 ≤ a → 0 ≤ h → 0 < a + h → dehnSet (goldberg5XIII0 a h) = 0) ∧
    (∀ p q f : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ f → 0 < p + q + f → dehnSet (goldberg5XIV1 p q f) = 0) ∧
    (∀ p q : ℝ, 0 ≤ p → 0 ≤ q → 0 < p + q → dehnSet (goldberg5XIV0 p q) = 0) := by sorry

/-- **Proposition 4, every member is chiral**: 5-VIII-1, 5-XI, 5-XII, 5-XIV-1; 5-XIII-1 except the right prisms `a = 0`,
`h = 2k`; 5-XIII-0 except `a, h = √2/4, 3√2/4`; 5-XIV-0 except `p = q = √2/4` (the two excepted members are achiral) -/
theorem goldbergPentahedra_chiral :
    (∀ h c W : ℝ, 0 < h → 0 < c → 3 * (h * c) < W → ¬ Achiral (goldberg5VIII1 h c W)) ∧
    (∀ a l : ℝ, 0 < a → 0 < l → l < 1 → ¬ Achiral (goldberg5XI a l)) ∧ (∀ a h : ℝ, 0 < a → 0 < h → ¬ Achiral (goldberg5XII a h)) ∧
    (∀ a h k : ℝ, 0 ≤ a → 0 < k → k < h → ¬ (a = 0 ∧ h = 2 * k) → ¬ Achiral (goldberg5XIII1 a h k)) ∧
    (∀ p q f : ℝ, 0 ≤ p → 0 ≤ q → 0 < p + q → 0 < f → ¬ Achiral (goldberg5XIV1 p q f)) ∧
    (∀ a h : ℝ, 0 ≤ a → 0 < h → ¬ (a = √2 / 4 ∧ h = 3 * √2 / 4) → ¬ Achiral (goldberg5XIII0 a h)) ∧
    (∀ p q : ℝ, 0 ≤ p → 0 ≤ q → 0 < p + q → ¬ (p = √2 / 4 ∧ q = √2 / 4) → ¬ Achiral (goldberg5XIV0 p q)) := by sorry

/-- **5-I, the complete achiral set**: a triangular prism (base `0, b, c`, lateral edge `d`) is achiral exactly when it is
a right prism, or its base is isosceles with the lateral edge in its mirror plane (apex `0`, `b` or `c`); else chiral -/
theorem goldberg5I_achiral_iff (b₁ c₁ c₂ d₁ d₂ d₃ : ℝ) (hb : b₁ ≠ 0) (hc : c₂ ≠ 0) (hd : d₃ ≠ 0) :
    Achiral (goldberg5I b₁ c₁ c₂ d₁ d₂ d₃) ↔ (d₁ = 0 ∧ d₂ = 0) ∨ (c₁ ^ 2 + c₂ ^ 2 = b₁ ^ 2 ∧ b₁ * d₁ = c₁ * d₁ + c₂ * d₂) ∨
      (c₁ ^ 2 + c₂ ^ 2 = 2 * b₁ * c₁ ∧ c₁ * d₁ + c₂ * d₂ = 0) ∨ (2 * c₁ = b₁ ∧ d₁ = 0) := by sorry

/-- **5-I, the isosceles prisms are achiral** (apex `0`, apex `b`, apex `c`), with fewer conditions than above -/
theorem goldberg5I_achiral_apex :
    (∀ b₁ c₁ c₂ d₁ d₂ d₃ : ℝ, c₂ ≠ 0 → c₁ ^ 2 + c₂ ^ 2 = b₁ ^ 2 → b₁ * d₁ = c₁ * d₁ + c₂ * d₂ → Achiral (goldberg5I b₁ c₁ c₂ d₁ d₂ d₃)) ∧
    (∀ b₁ c₁ c₂ d₁ d₂ d₃ : ℝ, c₂ ≠ 0 → c₁ ^ 2 + c₂ ^ 2 = 2 * b₁ * c₁ → c₁ * d₁ + c₂ * d₂ = 0 → Achiral (goldberg5I b₁ c₁ c₂ d₁ d₂ d₃)) ∧
    (∀ c₁ c₂ d₂ d₃ : ℝ, Achiral (goldberg5I (2 * c₁) c₁ c₂ 0 d₂ d₃)) := by sorry

/-- **the ends of the ranges**: `k = 0` of 5-XIII-1 is 5-XIII-0, `f = 0` of 5-XIV-1 is 5-XIV-0, and 5-XIV-0 on
`p = q` is 5-XIII-0 with `h = 3a`; the end `k = h` of 5-XIII-1 is chiral; 5-XIII-1 and 5-XIV-1 on the closed ranges -/
theorem goldbergPentahedra_ends :
    (∀ a h : ℝ, goldberg5XIII1 a h 0 = goldberg5XIII0 a h) ∧ (∀ p q : ℝ, goldberg5XIV1 p q 0 = goldberg5XIV0 p q) ∧
    (∀ p : ℝ, goldberg5XIV0 p p = goldberg5XIII0 p (3 * p)) ∧ (∀ a h : ℝ, 0 ≤ a → 0 < h → ¬ Achiral (goldberg5XIII1 a h h)) ∧
    (∀ a h k : ℝ, 0 ≤ a → 0 < h → 0 ≤ k → k ≤ h → ¬ (a = 0 ∧ h = 2 * k) → ¬ (a = √2 / 4 ∧ h = 3 * √2 / 4 ∧ k = 0) → ¬ Achiral (goldberg5XIII1 a h k)) ∧
    (∀ p q f : ℝ, 0 ≤ p → 0 ≤ q → 0 < p + q → 0 ≤ f → ¬ (p = √2 / 4 ∧ q = √2 / 4 ∧ f = 0) → ¬ Achiral (goldberg5XIV1 p q f)) := by sorry

end GoldbergRevisited
