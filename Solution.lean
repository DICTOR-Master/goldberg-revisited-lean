module

public import Mathlib
public import GoldbergRevisited.CubePyramid
public import GoldbergRevisited.FamilyControls
public import GoldbergRevisited.FamilyIV
public import GoldbergRevisited.Penta5V
public import GoldbergRevisited.Penta5VI0
public import GoldbergRevisited.Penta5VII
public import GoldbergRevisited.PentaColumns
public import GoldbergRevisited.PentaControls
public import GoldbergRevisited.DirectPenta
public import GoldbergRevisited.ChiralPenta
public import GoldbergRevisited.RegionCerts
public import GoldbergRevisited.DehnPenta
public import GoldbergRevisited.ChiralPentaEnds
public import GoldbergRevisited.ChiralPrism

@[expose] public section

/-!
# Goldberg Revisited: all nineteen of Goldberg's space-filling pentahedra (every member of each family), the centre pyramid of the cube and the TRD trapezoid pyramid fill space (proved)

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

/-! Proofs: `Cert.tiles` (`GoldbergRevisited/Tiling.lean`) gives the strengthened tiling (convex body, countable,
cover, disjoint interiors, locally finite) from a checked certificate; `Cert.tiles_conj_lattice` and `tiles_map`
(`Transfer.lean`) carry it by a linear map commuting with the linear parts of the motions (5-II-0 diagonal, 5-III and
5-IV circulant; the conjugated motions keep their orthogonal parts, and their translations are carried through the map);
5-V, 5-VI-0, 5-VII have single rational certificates on the Sommerville No. 1 honeycomb (`Penta5V.lean`,
`Penta5VI0.lean`, `Penta5VII.lean`). The other thirteen entries are truncated triangular prisms (`tp`,
`TruncPrism.lean`: both descriptions, slicing, images under isometries; a prism with parallel ends fills space,
certificate `prismCert`) cut from a piece that already fills space and exchanged by an isometry (split lemma
`fillsSpace_of_split`, `Split.lean`): 5-IX, 5-X, 5-VI-1 (`PentaCuts.lean`), 5-I, 5-II-1, 5-VIII (`PentaPrisms.lean`),
5-XII, 5-XIII, 5-XIV (`PentaColumns.lean`); 5-XI is the part of the family-1 tetrahedron on one side of a plane
(clipping lemma `clip_subset`). -/

namespace GoldbergRevisited

/-- **the centre pyramid of the cube tiles space by isometric copies** -/
theorem cubePyramid_fillsSpace : FillsSpace cubePyramid := pyr_fillsSpace

/-- **six copies and their `ℤ³` translates**: six isometries `g k` such that the copies `g k` followed by the
integer translations tile space -/
theorem cubePyramid_tiles_Z3 :
    ∃ g : Fin 6 → Space ≃ᵃⁱ[ℝ] Space,
      IsTiling cubePyramid (fun p : Fin 6 × (Fin 3 → ℤ) => (g p.1).trans (intShift p.2)) :=
  pyr_tiles_Z3

/-! ## Goldberg's families 5-II-0 and 5-III: every member tiles space -/

/-- **every member of Goldberg's 5-II-0 (trapezoidal pyramid) tiles space by isometric copies**: all rhombus
half-diagonals `p, q > 0` and all slopes `s > 0` -/
theorem goldberg5II0_fillsSpace (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    FillsSpace (goldberg5II0 p q s) :=
  iiFamily_fillsSpace p q s hp hq hs

/-- **5-II-0, a periodic tiling**: there are four placed copies `g k` (placements existential) such that, followed by the translations of the lattice with basis
`(p, -q, 0)`, `(p, q, 0)`, `(0, 0, 4 s p)`, they tile space -/
theorem goldberg5II0_tiles_lattice (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    ∃ g : Fin 4 → Space ≃ᵃⁱ[ℝ] Space,
      IsTiling (goldberg5II0 p q s) (fun i : Fin 4 × (Fin 3 → ℤ) => (g i.1).trans
        (AffineIsometryEquiv.constVAdd ℝ Space
          ((i.2 0 : ℝ) • !₂[p, -q, 0] + (i.2 1 : ℝ) • !₂[p, q, 0] + (i.2 2 : ℝ) • !₂[0, 0, 4 * (s * p)]))) :=
  iiFamily_tiles_lattice p q s hp hq hs

/-- **the member of 5-II-0 with rhombus angle 120 degrees** (`q / p = √3`, slope `√2/2`) tiles space -/
theorem goldberg5II0_rhombus120_fillsSpace : FillsSpace (goldberg5II0 (√3 / 6) (1 / 2) (√2 / 2)) :=
  trd_member_fillsSpace

/-- **the TRD trapezoid pyramid is congruent to that member and tiles space** -/
theorem trdTrapezoidPyramid_congruent :
    ∃ g : Space ≃ᵃⁱ[ℝ] Space, g '' goldberg5II0 (√3 / 6) (1 / 2) (√2 / 2) = trdTrapezoidPyramid :=
  ⟨trdIso, trdIso_image⟩

theorem trdTrapezoidPyramid_fillsSpace : FillsSpace trdTrapezoidPyramid :=
  trd_fillsSpace

/-- **every member of Goldberg's 5-III (rhombic pyramid) tiles space by isometric copies**: the centre pyramid on a
face of every non-degenerate rhombohedron with threefold symmetry about a body diagonal (trigonal; edges `(r, s, s)`,
`(s, r, s)`, `(s, s, r)`, `r ≠ s`, `r + 2 s ≠ 0`) -/
theorem goldberg5III_fillsSpace (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    FillsSpace (goldberg5III r s) :=
  iiiFamily_fillsSpace r s h1 h2

/-- **5-III, a periodic tiling**: there are six placed copies `g k` (placements existential) such that, followed by the
translations of the lattice spanned by the rhombohedron edges `(r, s, s)`, `(s, r, s)`, `(s, s, r)`, they tile space -/
theorem goldberg5III_tiles_lattice (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    ∃ g : Fin 6 → Space ≃ᵃⁱ[ℝ] Space,
      IsTiling (goldberg5III r s) (fun i : Fin 6 × (Fin 3 → ℤ) => (g i.1).trans
        (AffineIsometryEquiv.constVAdd ℝ Space
          ((i.2 0 : ℝ) • !₂[r, s, s] + (i.2 1 : ℝ) • !₂[s, r, s] + (i.2 2 : ℝ) • !₂[s, s, r]))) :=
  iiiFamily_tiles_lattice r s h1 h2

/-- **the cube's centre pyramid is the member `r = 1, s = 0` of 5-III** -/
theorem goldberg5III_one_zero : goldberg5III 1 0 = cubePyramid := iiiFamily_cube

/-! ## Goldberg's 5-IV (every member), 5-V, 5-VI-0, 5-VII -/

/-- **every member of Goldberg's 5-IV (rhombic pyramid, one third of a rhombohedron) fills space**: one third of
every non-degenerate rhombohedron with threefold symmetry about a body diagonal (trigonal; edges `(r, s, s)`,
`(s, r, s)`, `(s, s, r)`, `r ≠ s`, `r + 2 s ≠ 0`) -/
theorem goldberg5IV_fillsSpace (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    FillsSpace (goldberg5IV r s) :=
  ivFamily_fillsSpace r s h1 h2

/-- **5-IV, a periodic tiling**: there are three placed copies `g k` (placements existential) such that, followed by the
translations of the lattice spanned by the rhombohedron edges `(r, s, s)`, `(s, r, s)`, `(s, s, r)`, they tile space -/
theorem goldberg5IV_tiles_lattice (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    ∃ g : Fin 3 → Space ≃ᵃⁱ[ℝ] Space,
      IsTiling (goldberg5IV r s) (fun i : Fin 3 × (Fin 3 → ℤ) => (g i.1).trans
        (AffineIsometryEquiv.constVAdd ℝ Space
          ((i.2 0 : ℝ) • !₂[r, s, s] + (i.2 1 : ℝ) • !₂[s, r, s] + (i.2 2 : ℝ) • !₂[s, s, r]))) :=
  ivFamily_tiles_lattice r s h1 h2

/-- **Goldberg's 5-V (half of the regular sphenoid) fills space** -/
theorem goldberg5V_fillsSpace : FillsSpace goldberg5V := goldberg5V_fillsSpace'

/-- **Goldberg's 5-VI-0 (half of 5-V by a plane through its 2-fold axis) fills space** -/
theorem goldberg5VI0_fillsSpace : FillsSpace goldberg5VI0 := goldberg5VI0_fillsSpace'

/-- **Goldberg's 5-VII (half of 5-V by its mirror plane) fills space** -/
theorem goldberg5VII_fillsSpace : FillsSpace goldberg5VII := goldberg5VII_fillsSpace'

/-! ## The remaining pentahedra of Goldberg's table: every member fills space -/

/-- **Goldberg's 5-I: every triangular prism fills space** -/
theorem goldberg5I_fillsSpace (b₁ c₁ c₂ d₁ d₂ d₃ : ℝ) (hb : b₁ ≠ 0) (hc : c₂ ≠ 0) (hd : d₃ ≠ 0) :
    FillsSpace (goldberg5I b₁ c₁ c₂ d₁ d₂ d₃) :=
  g5I_fillsSpace b₁ c₁ c₂ d₁ d₂ d₃ hb hc hd

/-- **every member of Goldberg's 5-II-1 (truncated prism) fills space**: `p, q, s > 0`, `s p < h₀` -/
theorem goldberg5II1_fillsSpace (p q s h₀ : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hu : s * p < h₀) :
    FillsSpace (goldberg5II1 p q s h₀) :=
  g5II1_fillsSpace p q s h₀ hp.ne' hq.ne' (mul_pos hs hp).le hu.le ((mul_pos hs hp).trans hu)

/-- **every member of Goldberg's 5-VI-1 (truncated prism) fills space**: `0 < k < 1` -/
theorem goldberg5VI1_fillsSpace (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1) : FillsSpace (goldberg5VI1 k) :=
  g5VI1_fillsSpace k (by linarith) hk1.le

/-- **every member of Goldberg's 5-VIII-1 (truncated prism) fills space**: `h, c > 0`, `3 h c < W` -/
theorem goldberg5VIII1_fillsSpace (h c W : ℝ) (hh : 0 < h) (hc : 0 < c) (hW : 3 * (h * c) < W) :
    FillsSpace (goldberg5VIII1 h c W) :=
  g5VIII1_fillsSpace h c W hh hc hW

/-- **every member of Goldberg's 5-VIII-0 (trapezoidal pyramid) fills space**: `h, c > 0` -/
theorem goldberg5VIII0_fillsSpace (h c : ℝ) (hh : 0 < h) (hc : 0 < c) : FillsSpace (goldberg5VIII0 h c) :=
  g5VIII0_fillsSpace h c hh hc

/-- **every member of Goldberg's 5-IX (trapezoidal pyramid) fills space**: `0 < a < 2` -/
theorem goldberg5IX_fillsSpace (a : ℝ) (ha0 : 0 < a) (ha2 : a < 2) : FillsSpace (goldberg5IX a) :=
  g5IX_fillsSpace a ha0.le ha2.le

/-- **every member of Goldberg's 5-X (trapezoidal pyramid) fills space**: `0 < t < 1` -/
theorem goldberg5X_fillsSpace (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) : FillsSpace (goldberg5X t) :=
  g5X_fillsSpace t ht0.le ht1.le

/-- **every member of Goldberg's 5-XI (truncated pyramid) fills space**: `a > 0`, `0 < l < 1` -/
theorem goldberg5XI_fillsSpace (a l : ℝ) (ha : 0 < a) (hl0 : 0 < l) (hl1 : l < 1) :
    FillsSpace (goldberg5XI a l) :=
  g5XI_fillsSpace a l ha hl0 hl1

/-- **every member of Goldberg's 5-XII (truncated prism) fills space**: `a, h > 0` -/
theorem goldberg5XII_fillsSpace (a h : ℝ) (ha : 0 < a) (hh : 0 < h) : FillsSpace (goldberg5XII a h) :=
  g5XII_fillsSpace a h ha.le hh.le (by linarith)

/-- **every member of Goldberg's 5-XIII-1 (truncated prism) fills space**: `a, h > 0`, `0 < k < h` -/
theorem goldberg5XIII1_fillsSpace (a h k : ℝ) (ha : 0 < a) (hh : 0 < h) (hk0 : 0 < k) (hkh : k < h) :
    FillsSpace (goldberg5XIII1 a h k) :=
  by rw [g5XIII1_eq]; exact tp13_fillsSpace a h k ha.le hh.le (by linarith) hk0.le hkh.le

/-- **every member of Goldberg's 5-XIII-0 (trapezoidal pyramid) fills space**: `a, h > 0` -/
theorem goldberg5XIII0_fillsSpace (a h : ℝ) (ha : 0 < a) (hh : 0 < h) : FillsSpace (goldberg5XIII0 a h) :=
  by rw [g5XIII0_eq]; exact tp13_fillsSpace a h 0 ha.le hh.le (by linarith) le_rfl hh.le

/-- **every member of Goldberg's 5-XIV-1 (truncated prism) fills space**: `p, q, f > 0` -/
theorem goldberg5XIV1_fillsSpace (p q f : ℝ) (hp : 0 < p) (hq : 0 < q) (hf : 0 < f) :
    FillsSpace (goldberg5XIV1 p q f) :=
  by rw [g5XIV1_eq]; exact tp14_fillsSpace p q f hp.le hq.le hf.le (by linarith)

/-- **every member of Goldberg's 5-XIV-0 (trapezoidal pyramid) fills space**: `p, q > 0` -/
theorem goldberg5XIV0_fillsSpace (p q : ℝ) (hp : 0 < p) (hq : 0 < q) : FillsSpace (goldberg5XIV0 p q) :=
  by rw [g5XIV0_eq]; exact tp14_fillsSpace p q 0 hp.le hq.le le_rfl (by linarith)

/-! ## Proposition 4 (paper #129): Goldberg's pentahedra by directly congruent copies -/

/-- **5-I, the representative of Table 4** (base `0, (4, 0, 0), (1, 3, 0)`, lateral edge `(1, 1, 3)`) fills space by directly congruent copies -/
theorem goldberg5I_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5I 4 1 3 1 1 3) :=
  g5I_rep_direct

/-- **every member of 5-II-1 fills space by directly congruent copies**: `p, q, s > 0`, `s p < h₀` -/
theorem goldberg5II1_fillsSpaceDirect (p q s h₀ : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hu : s * p < h₀) :
    FillsSpaceDirect (goldberg5II1 p q s h₀) :=
  g5II1_direct p q s h₀ hp hq hs hu

/-- **every member of 5-II-0 fills space by directly congruent copies**: `p, q, s > 0` -/
theorem goldberg5II0_fillsSpaceDirect (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    FillsSpaceDirect (goldberg5II0 p q s) :=
  g5II0_direct p q s hp hq hs

/-- **every member of 5-III fills space by directly congruent copies**: `r ≠ s`, `r + 2 s ≠ 0` -/
theorem goldberg5III_fillsSpaceDirect (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    FillsSpaceDirect (goldberg5III r s) :=
  g5III_direct r s h1 h2

/-- **every member of 5-IV fills space by directly congruent copies**: `r ≠ s`, `r + 2 s ≠ 0` -/
theorem goldberg5IV_fillsSpaceDirect (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    FillsSpaceDirect (goldberg5IV r s) :=
  g5IV_direct r s h1 h2

/-- **5-V fills space by directly congruent copies** -/
theorem goldberg5V_fillsSpaceDirect : FillsSpaceDirect goldberg5V :=
  g5V_direct

/-- **every member of 5-VI-1 fills space by directly congruent copies**: `0 < k < 1` -/
theorem goldberg5VI1_fillsSpaceDirect (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1) : FillsSpaceDirect (goldberg5VI1 k) :=
  g5VI1_direct k (by linarith) hk1.le

/-- **5-VI-0 fills space by directly congruent copies** -/
theorem goldberg5VI0_fillsSpaceDirect : FillsSpaceDirect goldberg5VI0 :=
  g5VI0_direct

/-- **5-VII fills space by directly congruent copies** -/
theorem goldberg5VII_fillsSpaceDirect : FillsSpaceDirect goldberg5VII :=
  g5VII_direct

/-- **5-VIII-1, the representative of Table 4** (`h, cot θ, W = 1, 1/2, 4`) fills space by directly congruent copies -/
theorem goldberg5VIII1_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5VIII1 1 (1 / 2) 4) :=
  g5VIII1_rep_direct

/-- **5-VIII-0, the representative of Table 4** (`h, cot θ = 1, 1/2`) fills space by directly congruent copies -/
theorem goldberg5VIII0_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5VIII0 1 (1 / 2)) :=
  g5VIII0_rep_direct

/-- **every member of 5-IX fills space by directly congruent copies**: `0 < a < 2` -/
theorem goldberg5IX_fillsSpaceDirect (a : ℝ) (ha0 : 0 < a) (ha2 : a < 2) : FillsSpaceDirect (goldberg5IX a) :=
  g5IX_direct a ha0.le ha2.le

/-- **every member of 5-X fills space by directly congruent copies**: `0 < t < 1` -/
theorem goldberg5X_fillsSpaceDirect (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) : FillsSpaceDirect (goldberg5X t) :=
  g5X_direct t ht0.le ht1.le

/-- **5-XI, the representative of Table 4** (`a, λ = 1/2, 1/3`) fills space by directly congruent copies -/
theorem goldberg5XI_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5XI (1 / 2) (1 / 3)) :=
  g5XI_rep_direct

/-- **5-XII, the representative of Table 4** (`a, h = 1/2, 1`) fills space by directly congruent copies -/
theorem goldberg5XII_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5XII (1 / 2) 1) :=
  g5XII_rep_direct

/-- **5-XIII-1, the representative of Table 4** (`a, h, k = 1/2, 1, 1/3`) fills space by directly congruent copies -/
theorem goldberg5XIII1_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5XIII1 (1 / 2) 1 (1 / 3)) :=
  g5XIII1_rep_direct

/-- **5-XIII-0, the representative of Table 4** (`a, h = 1/2, 1`) fills space by directly congruent copies -/
theorem goldberg5XIII0_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5XIII0 (1 / 2) 1) :=
  g5XIII0_rep_direct

/-- **5-XIV-1, the representative of Table 4** (`p, q, f = 1/2, 1, 1/3`) fills space by directly congruent copies -/
theorem goldberg5XIV1_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5XIV1 (1 / 2) 1 (1 / 3)) :=
  g5XIV1_rep_direct

/-- **5-XIV-0, the representative of Table 4** (`p, q = 1/2, 1`) fills space by directly congruent copies -/
theorem goldberg5XIV0_fillsSpaceDirect_rep : FillsSpaceDirect (goldberg5XIV0 (1 / 2) 1) :=
  g5XIV0_rep_direct

/-! ## Proposition 4 (paper #129): the six achiral pieces (a reflection maps the piece onto itself) -/

/-- **every member of 5-II-1 is achiral**: an isometry of determinant `-1` maps it onto itself -/
theorem goldberg5II1_achiral (p q s h₀ : ℝ) :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5II1 p q s h₀ = goldberg5II1 p q s h₀ :=
  goldberg5II1_achiral' p q s h₀

/-- **every member of 5-II-0 is achiral** -/
theorem goldberg5II0_achiral (p q s : ℝ) :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5II0 p q s = goldberg5II0 p q s :=
  goldberg5II0_achiral' p q s

/-- **every member of 5-III is achiral** -/
theorem goldberg5III_achiral (r s : ℝ) :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5III r s = goldberg5III r s :=
  goldberg5III_achiral' r s

/-- **every member of 5-IV is achiral** -/
theorem goldberg5IV_achiral (r s : ℝ) :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5IV r s = goldberg5IV r s :=
  goldberg5IV_achiral' r s

/-- **5-V is achiral** -/
theorem goldberg5V_achiral :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5V = goldberg5V :=
  goldberg5V_achiral'

/-- **5-VII is achiral** -/
theorem goldberg5VII_achiral :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5VII = goldberg5VII :=
  goldberg5VII_achiral'

/-- **5-I at the representative `B, C = (4, 0, 0), (1, 3, 0)`, lateral edge `(1, 1, 3)`, is chiral** -/
theorem goldberg5I_chiral_rep :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5I 4 1 3 1 1 3 = goldberg5I 4 1 3 1 1 3 :=
  g5I_rep_chiral

/-- **5-VI-0 is chiral** -/
theorem goldberg5VI0_chiral :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5VI0 = goldberg5VI0 :=
  g5VI0_chiral

/-- **5-VIII-1 at `h, cot θ, W = 1, 1/2, 4` is chiral** -/
theorem goldberg5VIII1_chiral_rep :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5VIII1 1 (1 / 2) 4 = goldberg5VIII1 1 (1 / 2) 4 :=
  g5VIII1_rep_chiral

/-- **5-XI at `a, λ = 1/2, 1/3` is chiral** -/
theorem goldberg5XI_chiral_rep :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5XI (1 / 2) (1 / 3) = goldberg5XI (1 / 2) (1 / 3) :=
  g5XI_rep_chiral

/-- **5-XII at `a, h = 1/2, 1` is chiral** -/
theorem goldberg5XII_chiral_rep :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5XII (1 / 2) 1 = goldberg5XII (1 / 2) 1 :=
  g5XII_rep_chiral

/-- **5-XIII-1 at `a, h, k = 1/2, 1, 1/3` is chiral** -/
theorem goldberg5XIII1_chiral_rep :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5XIII1 (1 / 2) 1 (1 / 3) = goldberg5XIII1 (1 / 2) 1 (1 / 3) :=
  g5XIII1_rep_chiral

/-- **5-XIII-0 at `a, h = 1/2, 1` is chiral** -/
theorem goldberg5XIII0_chiral_rep :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5XIII0 (1 / 2) 1 = goldberg5XIII0 (1 / 2) 1 :=
  g5XIII0_rep_chiral

/-- **5-XIV-1 at `p, q, f = 1/2, 1, 1/3` is chiral** -/
theorem goldberg5XIV1_chiral_rep :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5XIV1 (1 / 2) 1 (1 / 3) = goldberg5XIV1 (1 / 2) 1 (1 / 3) :=
  g5XIV1_rep_chiral

/-- **5-XIV-0 at `p, q = 1/2, 1` is chiral** -/
theorem goldberg5XIV0_chiral_rep :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5XIV0 (1 / 2) 1 = goldberg5XIV0 (1 / 2) 1 :=
  g5XIV0_rep_chiral

/-- **every member of 5-VI-1 is chiral** -/
theorem goldberg5VI1_chiral (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1) :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5VI1 k = goldberg5VI1 k :=
  g5VI1_chiral k hk0 hk1

/-- **every member of 5-IX except `a = 1` is chiral** -/
theorem goldberg5IX_chiral (a : ℝ) (ha0 : 0 < a) (ha2 : a < 2) (ha1 : a ≠ 1) :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5IX a = goldberg5IX a :=
  g5IX_chiral a ha0 ha2 ha1

/-- **every member of 5-X is chiral** -/
theorem goldberg5X_chiral (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5X t = goldberg5X t :=
  g5X_chiral t ht0 ht1

/-- **every member of 5-VIII-0 is chiral** -/
theorem goldberg5VIII0_chiral (h c : ℝ) (hh : 0 < h) (hc : 0 < c) :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5VIII0 h c = goldberg5VIII0 h c :=
  g5VIII0_chiral h c hh hc

/-- **5-IX at `a = 1` is achiral (the mirror `x = 0`)** -/
theorem goldberg5IX_one_achiral :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5IX 1 = goldberg5IX 1 :=
  g5IX_one_achiral

/-- **every right prism of 5-I (lateral edge `(0, 0, d₃)`) is achiral** -/
theorem goldberg5I_right_achiral (b₁ c₁ c₂ d₃ : ℝ) :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5I b₁ c₁ c₂ 0 0 d₃ = goldberg5I b₁ c₁ c₂ 0 0 d₃ :=
  g5I_right_achiral b₁ c₁ c₂ d₃

/-- **5-XIII-0 at `a, h = √2/4, 3√2/4` is achiral** -/
theorem goldberg5XIII0_achiral_member :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5XIII0 (√2 / 4) (3 * √2 / 4) = goldberg5XIII0 (√2 / 4) (3 * √2 / 4) :=
  g5XIII0_achiral_member

/-- **5-XIV-0 at `p = q = √2/4` is achiral (the same solid as the member of 5-XIII-0)** -/
theorem goldberg5XIV0_achiral_member :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      σ '' goldberg5XIV0 (√2 / 4) (√2 / 4) = goldberg5XIV0 (√2 / 4) (√2 / 4) :=
  g5XIV0_achiral_member

/-! ## Theorem 2 of paper #129: Goldberg's Table II against his construction; his counts n and p -/

/-- **Theorem 2 (the rows are Goldberg's pieces)**: the corners of each row of `goldbergTable` span the piece of
Goldberg's construction at the representative of Table 4 -/
theorem goldbergTable_pieces :
    ∀ r ∈ goldbergTable, convexHull ℝ {z | ∃ v ∈ r.corners, z = framePt r.hex v} = r.piece :=
  table_pieces

/-- every column of a row with an angle cell is an edge of the piece, with the two facets named in the row -/
theorem goldbergTable_edges :
    ∀ r ∈ goldbergTable, ∀ e < r.angs.length, r.isEdge e = true →
      IsEdgeOf r.piece (r.pt (r.edge e).1) (r.pt (r.edge e).2.1) (r.pt (r.edge e).2.2.1) (r.pt (r.edge e).2.2.2) :=
  table_edges

/-- **Theorem 2 (the cells)**: every printed cell of Goldberg's Table II (lengths, angles and dashes) holds at his
construction exactly when it is not one of the cells of `goldbergDisagreements` -/
theorem goldbergTable_cells :
    ∀ r ∈ goldbergTable, ∀ c ∈ r.cells, (r.holds c ↔ (r.sym, c) ∉ goldbergDisagreements) :=
  table_cells

/-- 334 printed cells, 25 disagreements, each of them a printed cell -/
theorem goldbergTable_counts :
    (goldbergTable.map fun r => r.cells.length).sum = 334 ∧ goldbergDisagreements.length = 25 ∧
      (goldbergTable.map fun r => (r.cells.filter fun c => (r.sym, c) ∈ goldbergDisagreements).length).sum = 25 :=
  table_counts

/-- **the angle sums**: the true sum of each row; the printed sum is right except for 5-VIII-0; the printed cells add
up to the printed sum except for 5-I and 5-VIII-0 -/
theorem goldbergTable_sums :
    ∀ r ∈ goldbergTable, r.angleSum = r.trueSum.eval r.adefs r.ang ∧
      (r.angleSum = r.printedSum.eval r.adefs r.ang ↔ r.sym ≠ "5-VIII-0") ∧
      (r.rowSum = r.printedSum.eval r.adefs r.ang ↔ r.sym ∉ ["5-I", "5-VIII-0"]) :=
  table_sums

/-- **5-VIII-0**: the dihedral angles add up to `45π/12`, not the printed `48π/12` -/
theorem goldberg5VIII0_angleSum :
    row5VIII0.angleSum = 45 * Real.pi / 12 ∧ row5VIII0.angleSum ≠ 48 * Real.pi / 12 :=
  g5VIII0_angleSum

/-- **5-VI-0**: the three uncertain length cells, read with the radical restored (`√3/2`, `√3/2`, `√2`), are the
lengths of the construction; read as `3/2`, `3/2`, `2` they are not -/
theorem goldberg5VI0_radicals :
    (row5VI0.len 0 = √3 / 2 ∧ row5VI0.len 2 = √3 / 2 ∧ row5VI0.len 4 = √2) ∧
      (row5VI0.len 0 ≠ 3 / 2 ∧ row5VI0.len 2 ≠ 3 / 2 ∧ row5VI0.len 4 ≠ 2) :=
  g5VI0_radicals

/-- **5-I, every member**: the dihedral angles at the three lateral edges add up to `π` (the printed cell
`π - ξ - η` of the edge `CF`) -/
theorem goldberg5I_lateral (b₁ c₁ c₂ d₁ d₂ d₃ : ℝ) (hb : b₁ ≠ 0) (hd : d₃ ≠ 0) :
    dihedral !₂[0, 0, 0] !₂[d₁, d₂, d₃] !₂[b₁, 0, 0] !₂[c₁, c₂, 0] +
      dihedral !₂[b₁, 0, 0] !₂[b₁ + d₁, d₂, d₃] !₂[0, 0, 0] !₂[c₁, c₂, 0] +
      dihedral !₂[c₁, c₂, 0] !₂[c₁ + d₁, c₂ + d₂, d₃] !₂[0, 0, 0] !₂[b₁, 0, 0] = Real.pi :=
  g5I_lateral b₁ c₁ c₂ d₁ d₂ d₃ hb hd

/-- **Goldberg's counts n and p**: each region of `goldbergRegions` is made up exactly of that number of copies of the
piece, with pairwise disjoint interiors -/
theorem goldbergRegions_filled :
    ∀ x ∈ goldbergRegions, FilledBy x.2.1 x.2.2.1 x.2.2.2 :=
  regions_filled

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
open Set DehnCanon

/-- **a convex polytope with a lattice-periodic tiling of space by congruent copies has Dehn invariant zero**: the copies
are `G (k, x)`, `k < m`, `x` an integer vector, `G (k, x)` being `G (k, 0)` moved by `∑ x r • v r`; `d`: the dual vectors -/
theorem periodicTiling_dehnSet (v d : Fin 3 → Space) (hvd : ∀ r s, inner ℝ (d r) (v s) = if r = s then (1 : ℝ) else 0)
    {m : ℕ} {P : Set Space} (hP : IsPoly P) (G : Fin m × (Fin 3 → ℤ) → Space ≃ᵃⁱ[ℝ] Space)
    (hG : ∀ k x z, G (k, x) z = (∑ r, (x r : ℝ) • v r) + G (k, 0) z) (ht : IsTiling P G) : dehnSet P = 0 :=
  dehnSet_eq_zero_of_isTiling ⟨v, d, hvd⟩ hP G hG ht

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
    (∀ p q : ℝ, 0 ≤ p → 0 ≤ q → 0 < p + q → dehnSet (goldberg5XIV0 p q) = 0) :=
  ⟨goldberg5I_dehnSet, goldberg5II1_dehnSet, goldberg5II0_dehnSet, goldberg5III_dehnSet, goldberg5IV_dehnSet,
    goldberg5V_dehnSet, goldberg5VI1_dehnSet, goldberg5VI0_dehnSet, goldberg5VII_dehnSet, goldberg5VIII1_dehnSet,
    goldberg5VIII0_dehnSet, goldberg5IX_dehnSet, goldberg5X_dehnSet, goldberg5XI_dehnSet, goldberg5XII_dehnSet,
    goldberg5XIII1_dehnSet, goldberg5XIII0_dehnSet, goldberg5XIV1_dehnSet, goldberg5XIV0_dehnSet⟩

/-- **Proposition 4, every member is chiral**: 5-VIII-1, 5-XI, 5-XII, 5-XIV-1; 5-XIII-1 except the right prisms `a = 0`,
`h = 2k`; 5-XIII-0 except `a, h = √2/4, 3√2/4`; 5-XIV-0 except `p = q = √2/4` (the two excepted members are achiral) -/
theorem goldbergPentahedra_chiral :
    (∀ h c W : ℝ, 0 < h → 0 < c → 3 * (h * c) < W → ¬ Achiral (goldberg5VIII1 h c W)) ∧
    (∀ a l : ℝ, 0 < a → 0 < l → l < 1 → ¬ Achiral (goldberg5XI a l)) ∧ (∀ a h : ℝ, 0 < a → 0 < h → ¬ Achiral (goldberg5XII a h)) ∧
    (∀ a h k : ℝ, 0 ≤ a → 0 < k → k < h → ¬ (a = 0 ∧ h = 2 * k) → ¬ Achiral (goldberg5XIII1 a h k)) ∧
    (∀ p q f : ℝ, 0 ≤ p → 0 ≤ q → 0 < p + q → 0 < f → ¬ Achiral (goldberg5XIV1 p q f)) ∧
    (∀ a h : ℝ, 0 ≤ a → 0 < h → ¬ (a = √2 / 4 ∧ h = 3 * √2 / 4) → ¬ Achiral (goldberg5XIII0 a h)) ∧
    (∀ p q : ℝ, 0 ≤ p → 0 ≤ q → 0 < p + q → ¬ (p = √2 / 4 ∧ q = √2 / 4) → ¬ Achiral (goldberg5XIV0 p q)) :=
  ⟨Multi.goldberg5VIII1_chiral, Multi.goldberg5XI_chiral, Multi.goldberg5XII_chiral, Multi.goldberg5XIII1_chiral,
    Multi.goldberg5XIV1_chiral, Multi.goldberg5XIII0_chiral, Multi.goldberg5XIV0_chiral⟩

/-- **5-I, the complete achiral set**: a triangular prism (base `0, b, c`, lateral edge `d`) is achiral exactly when it is
a right prism, or its base is isosceles with the lateral edge in its mirror plane (apex `0`, `b` or `c`); else chiral -/
theorem goldberg5I_achiral_iff (b₁ c₁ c₂ d₁ d₂ d₃ : ℝ) (hb : b₁ ≠ 0) (hc : c₂ ≠ 0) (hd : d₃ ≠ 0) :
    Achiral (goldberg5I b₁ c₁ c₂ d₁ d₂ d₃) ↔ (d₁ = 0 ∧ d₂ = 0) ∨ (c₁ ^ 2 + c₂ ^ 2 = b₁ ^ 2 ∧ b₁ * d₁ = c₁ * d₁ + c₂ * d₂) ∨
      (c₁ ^ 2 + c₂ ^ 2 = 2 * b₁ * c₁ ∧ c₁ * d₁ + c₂ * d₂ = 0) ∨ (2 * c₁ = b₁ ∧ d₁ = 0) :=
  Multi.goldberg5I_achiral_iff b₁ c₁ c₂ d₁ d₂ d₃ hb hc hd

/-- **5-I, the isosceles prisms are achiral** (apex `0`, apex `b`, apex `c`), with fewer conditions than above -/
theorem goldberg5I_achiral_apex :
    (∀ b₁ c₁ c₂ d₁ d₂ d₃ : ℝ, c₂ ≠ 0 → c₁ ^ 2 + c₂ ^ 2 = b₁ ^ 2 → b₁ * d₁ = c₁ * d₁ + c₂ * d₂ → Achiral (goldberg5I b₁ c₁ c₂ d₁ d₂ d₃)) ∧
    (∀ b₁ c₁ c₂ d₁ d₂ d₃ : ℝ, c₂ ≠ 0 → c₁ ^ 2 + c₂ ^ 2 = 2 * b₁ * c₁ → c₁ * d₁ + c₂ * d₂ = 0 → Achiral (goldberg5I b₁ c₁ c₂ d₁ d₂ d₃)) ∧
    (∀ c₁ c₂ d₂ d₃ : ℝ, Achiral (goldberg5I (2 * c₁) c₁ c₂ 0 d₂ d₃)) :=
  ⟨Multi.goldberg5I_achiral_apex0, Multi.goldberg5I_achiral_apexB, Multi.goldberg5I_achiral_apexC⟩

/-- **the ends of the ranges**: `k = 0` of 5-XIII-1 is 5-XIII-0, `f = 0` of 5-XIV-1 is 5-XIV-0, and 5-XIV-0 on
`p = q` is 5-XIII-0 with `h = 3a`; the end `k = h` of 5-XIII-1 is chiral; 5-XIII-1 and 5-XIV-1 on the closed ranges -/
theorem goldbergPentahedra_ends :
    (∀ a h : ℝ, goldberg5XIII1 a h 0 = goldberg5XIII0 a h) ∧ (∀ p q : ℝ, goldberg5XIV1 p q 0 = goldberg5XIV0 p q) ∧
    (∀ p : ℝ, goldberg5XIV0 p p = goldberg5XIII0 p (3 * p)) ∧ (∀ a h : ℝ, 0 ≤ a → 0 < h → ¬ Achiral (goldberg5XIII1 a h h)) ∧
    (∀ a h k : ℝ, 0 ≤ a → 0 < h → 0 ≤ k → k ≤ h → ¬ (a = 0 ∧ h = 2 * k) → ¬ (a = √2 / 4 ∧ h = 3 * √2 / 4 ∧ k = 0) → ¬ Achiral (goldberg5XIII1 a h k)) ∧
    (∀ p q f : ℝ, 0 ≤ p → 0 ≤ q → 0 < p + q → 0 ≤ f → ¬ (p = √2 / 4 ∧ q = √2 / 4 ∧ f = 0) → ¬ Achiral (goldberg5XIV1 p q f)) :=
  ⟨Multi.g5XIII1_k0, Multi.g5XIV1_f0, Multi.g5XIV0_diag, Multi.goldberg5XIII1_kh_chiral,
    Multi.goldberg5XIII1_chiral_closed, Multi.goldberg5XIV1_chiral_closed⟩

end GoldbergRevisited
