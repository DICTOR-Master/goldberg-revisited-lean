module

public import Mathlib

@[expose] public section

/-!
# Goldberg Revisited: the definitions of the statements (copied from Challenge.lean)

All the definitions of `Challenge.lean`, copied word for word, in the same order and context, in this one
module: Lean names the auxiliary proof terms of a file after the first definition that needs one and reuses them,
so the comparator accepts the library only when the whole definitions block is one verbatim copy
(`scripts/compare_statements.py` checks this).

A solid `P` in Euclidean 3-space *fills space* (`FillsSpace P`) when some family of isometries of space
(rotations, reflections and translations), indexed by a countable type, carries `P` to copies that form a tiling
(`IsTiling`): `P` is a convex body (compact, convex, non-empty interior), and the copies cover space, have pairwise
disjoint interiors, and are locally finite (every bounded set meets only finitely many copies).

The first piece: the centre pyramid of the unit cube, with square base the face `z = 0` and apex the centre
`(1/2, 1/2, 1/2)`. Six of them make the cube: M. Goldberg, "The space-filling pentahedra", J. Combin. Theory A 13
(1972) 437–443, p. 441, "exploding a cube from its center into six square pyramids".

## The families 5-II-0, 5-III, 5-IV, 5-V, 5-VI-0, 5-VII and the TRD trapezoid pyramid

Two of Goldberg's families of space-filling pentahedra (M. Goldberg, "The space-filling pentahedra",
J. Combin. Theory A 13 (1972) 437–443, Table II), each as a set of corners depending on real parameters.

* `goldberg5II0 p q s` (Goldberg's 5-II-0, trapezoidal pyramid): the right prism over the rhombus with half-diagonals
  `p` (along `x`) and `q` (along `y`), cut by the planes `z = s x` and `z = 2 s p - s x` (the second the image of the
  first under the half-turn about the line `y = 0, z = s p`), is halved by its diagonal plane `y = 0`; this is
  Goldberg's 5-II-1 with the height chosen so that the two cuts meet on the edge `x = p`, which makes the piece a
  pyramid: apex `C = (p, 0, s p)` over the trapezoid `A, B, E, D` with parallel sides `AD = 4 s p` and `BE = 2 s p`.
  Corners `A (-p, 0, -s p)`, `B (0, q, 0)`, `C (p, 0, s p)`, `D (-p, 0, 3 s p)`, `E (0, q, 2 s p)`. Goldberg's range:
  every rhombus and every slope, `p, q, s > 0`. The rhombus angle at `A` is `2 arctan (q / p)`.
* `goldberg5III r s` (Goldberg's 5-III, rhombic pyramid): the rhombohedron with edge vectors `u = (r, s, s)`,
  `v = (s, r, s)`, `w = (s, s, r)` at the origin, exploded from its centre into six face pyramids; the piece is the
  pyramid with apex the centre `(u + v + w) / 2` over the face `0, u, u + v, v`. The edges have equal lengths and
  equal pairwise dot products `2 r s + s²`, so the rhombohedron has threefold symmetry about its body diagonal
  `x = y = z` (a trigonal rhombohedron); every trigonal rhombohedron is similar to one of these, and it is
  non-degenerate exactly when `r ≠ s` and `r + 2 s ≠ 0` (the determinant is `(r - s)² (r + 2 s)`).
  `r = 1, s = 0` is the centre pyramid of the unit cube.
* `trdTrapezoidPyramid`: the trapezoid pyramid of the trapezo-rhombic dodecahedron (TRD), half of the TRD study's
  shape (c) by its mirror plane through `A, F, G`. Its corners in the TRD frame are `A (0, 0, 0)`, `B (1, -2, -1)`,
  `C (1, -2, 1)`, `F (2, -1, -2)`, `G (2, -1, 2)`, with Gram matrix `e₁·e₁ = e₂·e₂ = 1/9`, `e₁·e₂ = 1/18`,
  `e₃·e₃ = 1/24`, `e₃ ⟂ e₁, e₂`; with `e₁ = (1/3, 0, 0)`, `e₂ = (1/6, √3/6, 0)`, `e₃ = (0, 0, √6/12)` (this Gram
  matrix) the corners are as below.
* `goldberg5IV r s` (Goldberg's 5-IV, rhombic pyramid, one third of a rhombohedron): the trigonal rhombohedron with
  edge vectors `u = (r, s, s)`, `v = (s, r, s)`, `w = (s, s, r)` cut into three pyramids from its 3-fold vertex `0`
  to the three faces at the opposite vertex `u + v + w`; the piece is the pyramid with apex `E = 0` over the face
  `A = u + v + w`, `B = w + u`, `C = w`, `D = w + v`. Non-degenerate exactly when `r ≠ s` and `r + 2 s ≠ 0`.
  `r = 1, s = 0`: one third of the unit cube.
* `goldberg5V` (Goldberg's 5-V, truncated prism): half of the regular sphenoid (Sommerville No. 1) with corners
  `(-1, 0, 0)`, `(1, 0, 0)`, `(0, -1, 1)`, `(0, 1, 1)` (two opposite edges of length 2, four of length `√3`), cut by
  the plane `z = 1/2` midway between the two edges of length 2: corners `A (-1, 0, 0)`, `B (-1/2, 1/2, 1/2)`,
  `C (-1/2, -1/2, 1/2)`, `D (1, 0, 0)`, `E (1/2, 1/2, 1/2)`, `F (1/2, -1/2, 1/2)`.
* `goldberg5VI0` (Goldberg's 5-VI-0, pyramid): `goldberg5V` cut by the plane `x = y` through its 2-fold axis:
  corners `A (-1, 0, 0)`, `B (-1/2, 1/2, 1/2)`, `C (-1/2, -1/2, 1/2)`, `D (0, 0, 0)`, `E (1/2, 1/2, 1/2)`.
* `goldberg5VII` (Goldberg's 5-VII, truncated prism): `goldberg5V` cut by its mirror plane `y = 0`: corners
  `A (-1, 0, 0)`, `B (-1/2, 0, 1/2)`, `C (-1/2, 1/2, 1/2)`, `D (1, 0, 0)`, `E (1/2, 0, 1/2)`, `F (1/2, 1/2, 1/2)`.

## The remaining pentahedra

The pieces of M. Goldberg, "The space-filling pentahedra", J. Combin. Theory A 13 (1972) 437–443, Table II
(5-I to 5-X) and "The space-filling pentahedra II", J. Combin. Theory A 17 (1974) 375–378, Table II part 3
(5-XI to 5-XIV), each the convex hull of its corners, with Goldberg's free parameters as real variables (the
constructions and letters of the study `2026-12-05-goldberg-revisited`, `scripts/pentahedra.py`).

* `goldberg5I b₁ c₁ c₂ d₁ d₂ d₃` (5-I, triangular prism): base `0, (b₁, 0, 0), (c₁, c₂, 0)`, lateral edge
  `(d₁, d₂, d₃)`; every triangular prism is congruent to one of these.
* `goldberg5II1 p q s h₀` (5-II-1, truncated prism): the right prism over the rhombus with half-diagonals `p`
  (along `x`) and `q` (along `y`), cut by the planes `z = s x` and `z = 2 h₀ - s x` and halved by the diagonal plane
  `y = 0`; `h₀ = s p` gives 5-II-0.
* `goldberg5VI1 k` (5-VI-1, truncated prism): 5-V cut by the plane `x = k y` through its 2-fold axis (`k = 1` gives
  5-VI-0).
* `goldberg5VIII1 h c W`, `goldberg5VIII0 h c` (5-VIII-1, 5-VIII-0; Goldberg 1972, Fig. 1): a quarter of the prism
  over the isosceles trapezoid `0 ≤ z ≤ h`, `c z ≤ x ≤ W - c z` (`c = cot θ`, `θ` the base angle) between `y = 0` and
  `y = h` (square end view): the vertical cut `x - c y = W/2 - h c/2` through the centre, then the diagonal plane
  `y + z = h` of the end square. `W = 3 h c` gives 5-VIII-0.
* `goldberg5IX a` (5-IX, trapezoidal pyramid): the centre pyramid of the cube `[-1, 1]³` over the face `z = -1`,
  cut by the vertical plane through its apex and the points `(-1, 1 - a, -1)`, `(1, a - 1, -1)`.
* `goldberg5X t` (5-X, trapezoidal pyramid): the pyramid with apex `0` over the face `w + span(u, v)` of the
  rhombohedron `u, v, w = (-1, 1, 1), (1, -1, 1), (1, 1, -1)` (5-IV with `r, s = -1, 1`), cut through its apex and
  altitude by the plane through `(1 - t, 1 + t, 1 - t)` and `(1 + t, 1 - t, t - 1)`.
* The 1974 pieces lie in the column over the equilateral triangle `O₁ = (0, 0)`, `O₂ = (1, 0)`,
  `O₃ = (1/2, √3/2)` (edge `e = 1`); a point `(O, z)` is written `(x, y, z)`.
  `goldberg5XII a h` (5-XII, truncated prism): corners at heights `0, a, 2a` and `3a + h, a + h, 2a + h` over
  `O₁, O₂, O₃` (Goldberg's family-1 tetrahedron `A D C' D'` with `AD'` lengthened by `h`, and `BE'`, `CF'` of length
  `h`). `goldberg5XIII1 a h k`, `goldberg5XIII0 a h` (5-XIII-1, 5-XIII-0): 5-XII halved through its 2-fold axis by
  the plane meeting `BE'` at height `a + h - k` and `CF'` at height `2a + k`. `goldberg5XIV1 p q f`,
  `goldberg5XIV0 p q` (5-XIV-1, 5-XIV-0): corners at heights `0, p, p + q` and `2p + q + f, 2p + 2q + f, p + q + f`.
  `goldberg5XI a l` (5-XI, truncated pyramid): the family-1 tetrahedron `A (O₁, 0)`, `D (O₂, a)`, `C' (O₃, 2a)`,
  `D' (O₁, 3a)` cut through its 2-fold axis by the plane through `B` on `AC'` with `C'B = l · C'A`.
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

end GoldbergRevisited
