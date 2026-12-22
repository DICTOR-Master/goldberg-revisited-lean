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

end GoldbergRevisited
