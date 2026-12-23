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

-- END DEFINITIONS

/-- **the centre pyramid of the cube tiles space by isometric copies** -/
theorem cubePyramid_fillsSpace : FillsSpace cubePyramid := by
  sorry

/-- **six copies and their `ℤ³` translates**: six isometries `g k` such that the copies `g k` followed by the
integer translations tile space -/
theorem cubePyramid_tiles_Z3 :
    ∃ g : Fin 6 → Space ≃ᵃⁱ[ℝ] Space,
      IsTiling cubePyramid (fun p : Fin 6 × (Fin 3 → ℤ) => (g p.1).trans (intShift p.2)) := by
  sorry

/-! ## Goldberg's families 5-II-0 and 5-III: every member tiles space -/

/-- **every member of Goldberg's 5-II-0 (trapezoidal pyramid) tiles space by isometric copies**: all rhombus
half-diagonals `p, q > 0` and all slopes `s > 0` -/
theorem goldberg5II0_fillsSpace (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    FillsSpace (goldberg5II0 p q s) := by
  sorry

/-- **5-II-0, a periodic tiling**: there are four placed copies `g k` (placements existential) such that, followed by the translations of the lattice with basis
`(p, -q, 0)`, `(p, q, 0)`, `(0, 0, 4 s p)`, they tile space -/
theorem goldberg5II0_tiles_lattice (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    ∃ g : Fin 4 → Space ≃ᵃⁱ[ℝ] Space,
      IsTiling (goldberg5II0 p q s) (fun i : Fin 4 × (Fin 3 → ℤ) => (g i.1).trans
        (AffineIsometryEquiv.constVAdd ℝ Space
          ((i.2 0 : ℝ) • !₂[p, -q, 0] + (i.2 1 : ℝ) • !₂[p, q, 0] + (i.2 2 : ℝ) • !₂[0, 0, 4 * (s * p)]))) := by
  sorry

/-- **the member of 5-II-0 with rhombus angle 120 degrees** (`q / p = √3`, slope `√2/2`) tiles space -/
theorem goldberg5II0_rhombus120_fillsSpace : FillsSpace (goldberg5II0 (√3 / 6) (1 / 2) (√2 / 2)) := by
  sorry

/-- **the TRD trapezoid pyramid is congruent to that member and tiles space** -/
theorem trdTrapezoidPyramid_congruent :
    ∃ g : Space ≃ᵃⁱ[ℝ] Space, g '' goldberg5II0 (√3 / 6) (1 / 2) (√2 / 2) = trdTrapezoidPyramid := by
  sorry

theorem trdTrapezoidPyramid_fillsSpace : FillsSpace trdTrapezoidPyramid := by
  sorry

/-- **every member of Goldberg's 5-III (rhombic pyramid) tiles space by isometric copies**: the centre pyramid on a
face of every non-degenerate rhombohedron with threefold symmetry about a body diagonal (trigonal; edges `(r, s, s)`,
`(s, r, s)`, `(s, s, r)`, `r ≠ s`, `r + 2 s ≠ 0`) -/
theorem goldberg5III_fillsSpace (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    FillsSpace (goldberg5III r s) := by
  sorry

/-- **5-III, a periodic tiling**: there are six placed copies `g k` (placements existential) such that, followed by the
translations of the lattice spanned by the rhombohedron edges `(r, s, s)`, `(s, r, s)`, `(s, s, r)`, they tile space -/
theorem goldberg5III_tiles_lattice (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    ∃ g : Fin 6 → Space ≃ᵃⁱ[ℝ] Space,
      IsTiling (goldberg5III r s) (fun i : Fin 6 × (Fin 3 → ℤ) => (g i.1).trans
        (AffineIsometryEquiv.constVAdd ℝ Space
          ((i.2 0 : ℝ) • !₂[r, s, s] + (i.2 1 : ℝ) • !₂[s, r, s] + (i.2 2 : ℝ) • !₂[s, s, r]))) := by
  sorry

/-- **the cube's centre pyramid is the member `r = 1, s = 0` of 5-III** -/
theorem goldberg5III_one_zero : goldberg5III 1 0 = cubePyramid := by
  sorry

/-! ## Goldberg's 5-IV (every member), 5-V, 5-VI-0, 5-VII -/

/-- **every member of Goldberg's 5-IV (rhombic pyramid, one third of a rhombohedron) fills space**: one third of
every non-degenerate rhombohedron with threefold symmetry about a body diagonal (trigonal; edges `(r, s, s)`,
`(s, r, s)`, `(s, s, r)`, `r ≠ s`, `r + 2 s ≠ 0`) -/
theorem goldberg5IV_fillsSpace (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    FillsSpace (goldberg5IV r s) := by
  sorry

/-- **5-IV, a periodic tiling**: there are three placed copies `g k` (placements existential) such that, followed by the
translations of the lattice spanned by the rhombohedron edges `(r, s, s)`, `(s, r, s)`, `(s, s, r)`, they tile space -/
theorem goldberg5IV_tiles_lattice (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    ∃ g : Fin 3 → Space ≃ᵃⁱ[ℝ] Space,
      IsTiling (goldberg5IV r s) (fun i : Fin 3 × (Fin 3 → ℤ) => (g i.1).trans
        (AffineIsometryEquiv.constVAdd ℝ Space
          ((i.2 0 : ℝ) • !₂[r, s, s] + (i.2 1 : ℝ) • !₂[s, r, s] + (i.2 2 : ℝ) • !₂[s, s, r]))) := by
  sorry

/-- **Goldberg's 5-V (half of the regular sphenoid) fills space** -/
theorem goldberg5V_fillsSpace : FillsSpace goldberg5V := by
  sorry

/-- **Goldberg's 5-VI-0 (half of 5-V by a plane through its 2-fold axis) fills space** -/
theorem goldberg5VI0_fillsSpace : FillsSpace goldberg5VI0 := by
  sorry

/-- **Goldberg's 5-VII (half of 5-V by its mirror plane) fills space** -/
theorem goldberg5VII_fillsSpace : FillsSpace goldberg5VII := by
  sorry

/-! ## The remaining pentahedra of Goldberg's table: every member fills space -/

/-- **Goldberg's 5-I: every triangular prism fills space** -/
theorem goldberg5I_fillsSpace (b₁ c₁ c₂ d₁ d₂ d₃ : ℝ) (hb : b₁ ≠ 0) (hc : c₂ ≠ 0) (hd : d₃ ≠ 0) :
    FillsSpace (goldberg5I b₁ c₁ c₂ d₁ d₂ d₃) := by
  sorry

/-- **every member of Goldberg's 5-II-1 (truncated prism) fills space**: `p, q, s > 0`, `s p < h₀` -/
theorem goldberg5II1_fillsSpace (p q s h₀ : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hu : s * p < h₀) :
    FillsSpace (goldberg5II1 p q s h₀) := by
  sorry

/-- **every member of Goldberg's 5-VI-1 (truncated prism) fills space**: `0 < k < 1` -/
theorem goldberg5VI1_fillsSpace (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1) : FillsSpace (goldberg5VI1 k) := by
  sorry

/-- **every member of Goldberg's 5-VIII-1 (truncated prism) fills space**: `h, c > 0`, `3 h c < W` -/
theorem goldberg5VIII1_fillsSpace (h c W : ℝ) (hh : 0 < h) (hc : 0 < c) (hW : 3 * (h * c) < W) :
    FillsSpace (goldberg5VIII1 h c W) := by
  sorry

/-- **every member of Goldberg's 5-VIII-0 (trapezoidal pyramid) fills space**: `h, c > 0` -/
theorem goldberg5VIII0_fillsSpace (h c : ℝ) (hh : 0 < h) (hc : 0 < c) : FillsSpace (goldberg5VIII0 h c) := by
  sorry

/-- **every member of Goldberg's 5-IX (trapezoidal pyramid) fills space**: `0 < a < 2` -/
theorem goldberg5IX_fillsSpace (a : ℝ) (ha0 : 0 < a) (ha2 : a < 2) : FillsSpace (goldberg5IX a) := by
  sorry

/-- **every member of Goldberg's 5-X (trapezoidal pyramid) fills space**: `0 < t < 1` -/
theorem goldberg5X_fillsSpace (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) : FillsSpace (goldberg5X t) := by
  sorry

/-- **every member of Goldberg's 5-XI (truncated pyramid) fills space**: `a > 0`, `0 < l < 1` -/
theorem goldberg5XI_fillsSpace (a l : ℝ) (ha : 0 < a) (hl0 : 0 < l) (hl1 : l < 1) :
    FillsSpace (goldberg5XI a l) := by
  sorry

/-- **every member of Goldberg's 5-XII (truncated prism) fills space**: `a, h > 0` -/
theorem goldberg5XII_fillsSpace (a h : ℝ) (ha : 0 < a) (hh : 0 < h) : FillsSpace (goldberg5XII a h) := by
  sorry

/-- **every member of Goldberg's 5-XIII-1 (truncated prism) fills space**: `a, h > 0`, `0 < k < h` -/
theorem goldberg5XIII1_fillsSpace (a h k : ℝ) (ha : 0 < a) (hh : 0 < h) (hk0 : 0 < k) (hkh : k < h) :
    FillsSpace (goldberg5XIII1 a h k) := by
  sorry

/-- **every member of Goldberg's 5-XIII-0 (trapezoidal pyramid) fills space**: `a, h > 0` -/
theorem goldberg5XIII0_fillsSpace (a h : ℝ) (ha : 0 < a) (hh : 0 < h) : FillsSpace (goldberg5XIII0 a h) := by
  sorry

/-- **every member of Goldberg's 5-XIV-1 (truncated prism) fills space**: `p, q, f > 0` -/
theorem goldberg5XIV1_fillsSpace (p q f : ℝ) (hp : 0 < p) (hq : 0 < q) (hf : 0 < f) :
    FillsSpace (goldberg5XIV1 p q f) := by
  sorry

/-- **every member of Goldberg's 5-XIV-0 (trapezoidal pyramid) fills space**: `p, q > 0` -/
theorem goldberg5XIV0_fillsSpace (p q : ℝ) (hp : 0 < p) (hq : 0 < q) : FillsSpace (goldberg5XIV0 p q) := by
  sorry

/-! ## Proposition 4 (paper #129): Goldberg's pentahedra by directly congruent copies -/

/-- **5-I, the representative of Table 4** (base `0, (4, 0, 0), (1, 3, 0)`, lateral edge `(1, 1, 3)`) fills space by directly congruent copies -/
theorem goldberg5I_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5I 4 1 3 1 1 3) := by
  sorry

/-- **every member of 5-II-1 fills space by directly congruent copies**: `p, q, s > 0`, `s p < h₀` -/
theorem goldberg5II1_fillsSpaceDirect (p q s h₀ : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hu : s * p < h₀) :
    FillsSpaceDirect (goldberg5II1 p q s h₀) := by
  sorry

/-- **every member of 5-II-0 fills space by directly congruent copies**: `p, q, s > 0` -/
theorem goldberg5II0_fillsSpaceDirect (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    FillsSpaceDirect (goldberg5II0 p q s) := by
  sorry

/-- **every member of 5-III fills space by directly congruent copies**: `r ≠ s`, `r + 2 s ≠ 0` -/
theorem goldberg5III_fillsSpaceDirect (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    FillsSpaceDirect (goldberg5III r s) := by
  sorry

/-- **every member of 5-IV fills space by directly congruent copies**: `r ≠ s`, `r + 2 s ≠ 0` -/
theorem goldberg5IV_fillsSpaceDirect (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    FillsSpaceDirect (goldberg5IV r s) := by
  sorry

/-- **5-V fills space by directly congruent copies** -/
theorem goldberg5V_fillsSpaceDirect : FillsSpaceDirect goldberg5V := by
  sorry

/-- **every member of 5-VI-1 fills space by directly congruent copies**: `0 < k < 1` -/
theorem goldberg5VI1_fillsSpaceDirect (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1) : FillsSpaceDirect (goldberg5VI1 k) := by
  sorry

/-- **5-VI-0 fills space by directly congruent copies** -/
theorem goldberg5VI0_fillsSpaceDirect : FillsSpaceDirect goldberg5VI0 := by
  sorry

/-- **5-VII fills space by directly congruent copies** -/
theorem goldberg5VII_fillsSpaceDirect : FillsSpaceDirect goldberg5VII := by
  sorry

/-- **5-VIII-1, the representative of Table 4** (`h, cot θ, W = 1, 1/2, 4`) fills space by directly congruent copies -/
theorem goldberg5VIII1_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5VIII1 1 (1 / 2) 4) := by
  sorry

/-- **5-VIII-0, the representative of Table 4** (`h, cot θ = 1, 1/2`) fills space by directly congruent copies -/
theorem goldberg5VIII0_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5VIII0 1 (1 / 2)) := by
  sorry

/-- **every member of 5-IX fills space by directly congruent copies**: `0 < a < 2` -/
theorem goldberg5IX_fillsSpaceDirect (a : ℝ) (ha0 : 0 < a) (ha2 : a < 2) : FillsSpaceDirect (goldberg5IX a) := by
  sorry

/-- **every member of 5-X fills space by directly congruent copies**: `0 < t < 1` -/
theorem goldberg5X_fillsSpaceDirect (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) : FillsSpaceDirect (goldberg5X t) := by
  sorry

/-- **5-XI, the representative of Table 4** (`a, λ = 1/2, 1/3`) fills space by directly congruent copies -/
theorem goldberg5XI_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5XI (1 / 2) (1 / 3)) := by
  sorry

/-- **5-XII, the representative of Table 4** (`a, h = 1/2, 1`) fills space by directly congruent copies -/
theorem goldberg5XII_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5XII (1 / 2) 1) := by
  sorry

/-- **5-XIII-1, the representative of Table 4** (`a, h, k = 1/2, 1, 1/3`) fills space by directly congruent copies -/
theorem goldberg5XIII1_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5XIII1 (1 / 2) 1 (1 / 3)) := by
  sorry

/-- **5-XIII-0, the representative of Table 4** (`a, h = 1/2, 1`) fills space by directly congruent copies -/
theorem goldberg5XIII0_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5XIII0 (1 / 2) 1) := by
  sorry

/-- **5-XIV-1, the representative of Table 4** (`p, q, f = 1/2, 1, 1/3`) fills space by directly congruent copies -/
theorem goldberg5XIV1_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5XIV1 (1 / 2) 1 (1 / 3)) := by
  sorry

/-- **5-XIV-0, the representative of Table 4** (`p, q = 1/2, 1`) fills space by directly congruent copies -/
theorem goldberg5XIV0_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5XIV0 (1 / 2) 1) := by
  sorry

/-! ## Proposition 4 (paper #129): the six achiral pieces (an isometry of determinant `-1` maps the piece onto itself) -/

/-- **every member of 5-II-1 is achiral**: an isometry of determinant `-1` maps it onto itself -/
theorem goldberg5II1_achiral (p q s h₀ : ℝ) :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5II1 p q s h₀ = goldberg5II1 p q s h₀ := by
  sorry

/-- **every member of 5-II-0 is achiral** -/
theorem goldberg5II0_achiral (p q s : ℝ) :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5II0 p q s = goldberg5II0 p q s := by
  sorry

/-- **every member of 5-III is achiral** -/
theorem goldberg5III_achiral (r s : ℝ) :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5III r s = goldberg5III r s := by
  sorry

/-- **every member of 5-IV is achiral** -/
theorem goldberg5IV_achiral (r s : ℝ) :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5IV r s = goldberg5IV r s := by
  sorry

/-- **5-V is achiral** -/
theorem goldberg5V_achiral :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5V = goldberg5V := by
  sorry

/-- **5-VII is achiral** -/
theorem goldberg5VII_achiral :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5VII = goldberg5VII := by
  sorry

/-- **5-I at the representative `B, C = (4, 0, 0), (1, 3, 0)`, lateral edge `(1, 1, 3)`, is chiral** -/
theorem goldberg5I_chiral_rep :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5I 4 1 3 1 1 3 = goldberg5I 4 1 3 1 1 3 := by
  sorry

/-- **5-VI-0 is chiral** -/
theorem goldberg5VI0_chiral :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5VI0 = goldberg5VI0 := by
  sorry

/-- **5-VIII-1 at `h, cot θ, W = 1, 1/2, 4` is chiral** -/
theorem goldberg5VIII1_chiral_rep :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5VIII1 1 (1 / 2) 4 = goldberg5VIII1 1 (1 / 2) 4 := by
  sorry

/-- **5-XI at `a, λ = 1/2, 1/3` is chiral** -/
theorem goldberg5XI_chiral_rep :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5XI (1 / 2) (1 / 3) = goldberg5XI (1 / 2) (1 / 3) := by
  sorry

/-- **5-XII at `a, h = 1/2, 1` is chiral** -/
theorem goldberg5XII_chiral_rep :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5XII (1 / 2) 1 = goldberg5XII (1 / 2) 1 := by
  sorry

/-- **5-XIII-1 at `a, h, k = 1/2, 1, 1/3` is chiral** -/
theorem goldberg5XIII1_chiral_rep :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5XIII1 (1 / 2) 1 (1 / 3) = goldberg5XIII1 (1 / 2) 1 (1 / 3) := by
  sorry

/-- **5-XIII-0 at `a, h = 1/2, 1` is chiral** -/
theorem goldberg5XIII0_chiral_rep :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5XIII0 (1 / 2) 1 = goldberg5XIII0 (1 / 2) 1 := by
  sorry

/-- **5-XIV-1 at `p, q, f = 1/2, 1, 1/3` is chiral** -/
theorem goldberg5XIV1_chiral_rep :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5XIV1 (1 / 2) 1 (1 / 3) = goldberg5XIV1 (1 / 2) 1 (1 / 3) := by
  sorry

/-- **5-XIV-0 at `p, q = 1/2, 1` is chiral** -/
theorem goldberg5XIV0_chiral_rep :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5XIV0 (1 / 2) 1 = goldberg5XIV0 (1 / 2) 1 := by
  sorry

/-- **every member of 5-VI-1 is chiral** -/
theorem goldberg5VI1_chiral (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1) :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5VI1 k = goldberg5VI1 k := by
  sorry

/-- **every member of 5-IX except `a = 1` is chiral** -/
theorem goldberg5IX_chiral (a : ℝ) (ha0 : 0 < a) (ha2 : a < 2) (ha1 : a ≠ 1) :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5IX a = goldberg5IX a := by
  sorry

/-- **every member of 5-X is chiral** -/
theorem goldberg5X_chiral (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5X t = goldberg5X t := by
  sorry

/-- **every member of 5-VIII-0 is chiral** -/
theorem goldberg5VIII0_chiral (h c : ℝ) (hh : 0 < h) (hc : 0 < c) :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5VIII0 h c = goldberg5VIII0 h c := by
  sorry

/-- **5-IX at `a = 1` is achiral (the mirror `x = 0`)** -/
theorem goldberg5IX_one_achiral :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5IX 1 = goldberg5IX 1 := by
  sorry

/-- **every right prism of 5-I (lateral edge `(0, 0, d₃)`) is achiral** -/
theorem goldberg5I_right_achiral (b₁ c₁ c₂ d₃ : ℝ) :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5I b₁ c₁ c₂ 0 0 d₃ = goldberg5I b₁ c₁ c₂ 0 0 d₃ := by
  sorry

/-- **5-XIII-0 at `a, h = √2/4, 3√2/4` is achiral** -/
theorem goldberg5XIII0_achiral_member :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5XIII0 (√2 / 4) (3 * √2 / 4) = goldberg5XIII0 (√2 / 4) (3 * √2 / 4) := by
  sorry

/-- **5-XIV-0 at `p = q = √2/4` is achiral** (the two definitions have the same corner list as the member of 5-XIII-0 at
these values; the equality is not a compared statement) -/
theorem goldberg5XIV0_achiral_member :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5XIV0 (√2 / 4) (√2 / 4) = goldberg5XIV0 (√2 / 4) (√2 / 4) := by
  sorry

end GoldbergRevisited
