module

public import GoldbergRevisited.Basic

@[expose] public section

/-!
# Goldberg's Table II: lengths and dihedral angles from rational corners

The rows of the table (`Row`, in `Statement`) give each piece by rational coordinates in a frame with a rational Gram
matrix (`framePt`). Here every length and every dihedral angle of a row is reduced to rational arithmetic:

* `Row.len_eq`: the length of an edge is `√q` for the rational `q = Row.lenQ` (the Gram form of the frame);
* `Row.ang_eq`: the dihedral angle at an edge is `arccos (n / √d)` for the rationals `n = Row.cosN`, `d = Row.cosD`
  (inner products of the components orthogonal to the edge);
* the relations between angles used in the table (equal, supplementary, complementary, `2x + y = π`,
  `y = 2π - 2x`, rational multiples of `π` with rational squared cosine) and their negations follow from rational
  identities between the `n` and `d` (`arccos_*_of`), decided in the kernel;
* `Row.isEdgeOf_of`: a rational check that an edge with its two facets is a true edge of the convex hull of the
  corners (both planes support the hull, each witness strictly off the other plane).
-/

namespace GoldbergRevisited

open Set Real

/-! ## The frame -/

/-- the Gram form of the frame (`hex`: the equilateral-prism frame) -/
def gramQ (hex : Bool) (u v : Q3) : ℚ :=
  if hex then u 0 * v 0 + (u 0 * v 1 + u 1 * v 0) / 2 + u 1 * v 1 + u 2 * v 2
  else u 0 * v 0 + u 1 * v 1 + u 2 * v 2

theorem framePt_sub (hex : Bool) (u v : Q3) : framePt hex (u - v) = framePt hex u - framePt hex v := by
  cases hex <;> ext i <;> fin_cases i <;> simp [framePt] <;> ring

theorem inner_framePt (hex : Bool) (u v : Q3) :
    inner ℝ (framePt hex u) (framePt hex v) = (gramQ hex u v : ℝ) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  cases hex
  · simp [framePt, gramQ, PiLp.inner_apply, Fin.sum_univ_three]; ring
  · simp [framePt, gramQ, PiLp.inner_apply, Fin.sum_univ_three]
    linear_combination ((u 1 : ℝ) * v 1 / 4) * h3

/-- the dual point of a rational covector: `⟪dualPt ν, framePt u⟫ = ν · u` -/
noncomputable def dualPt (hex : Bool) (ν : Q3) : Space :=
  if hex then !₂[(ν 0 : ℝ), (2 * (ν 1 : ℝ) - ν 0) / √3, ν 2] else !₂[ν 0, ν 1, ν 2]

theorem inner_dualPt (hex : Bool) (ν u : Q3) : inner ℝ (dualPt hex ν) (framePt hex u) = (dotQ ν u : ℝ) := by
  have h3 : √3 ≠ 0 := by positivity
  cases hex
  · simp [framePt, dualPt, dotQ, PiLp.inner_apply, Fin.sum_univ_three]; ring
  · simp [framePt, dualPt, dotQ, PiLp.inner_apply, Fin.sum_univ_three]
    field_simp
    ring

/-! ## Dihedral angles by inner products -/

theorem inner_perpTo (e a b : Space) :
    inner ℝ (perpTo e a) (perpTo e b) = inner ℝ a b - inner ℝ a e * inner ℝ b e / inner ℝ e e := by
  unfold perpTo
  rcases eq_or_ne (inner ℝ e e) 0 with h | h
  · simp only [h, div_zero, zero_smul, sub_zero]
  · simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm e a,
      real_inner_comm e b]
    field_simp
    ring

theorem perpTo_sub (e u v : Space) : perpTo e (u - v) = perpTo e u - perpTo e v := by
  unfold perpTo; rw [inner_sub_left, sub_div, sub_smul]; abel

theorem perpTo_neg (e u : Space) : perpTo e (-u) = -perpTo e u := by
  unfold perpTo; rw [inner_neg_left, neg_div, neg_smul]; abel

/-- **the lateral dihedral angles of a triangular prism add up to `π`** (lateral edges `D - A = E - B = F - C`):
they are the angles of the cross-section triangle -/
theorem dihedral_prism (A B C D E F : Space) (hE : E - B = D - A) (hF : F - C = D - A)
    (hB : perpTo (D - A) (B - A) ≠ 0) :
    dihedral A D B C + dihedral B E A C + dihedral C F A B = π := by
  set b := perpTo (D - A) (B - A)
  set c := perpTo (D - A) (C - A)
  have h1 : dihedral A D B C = EuclideanGeometry.angle b 0 c := by
    simp only [dihedral, EuclideanGeometry.angle, vsub_eq_sub, sub_zero, b, c]
  have h2 : dihedral B E A C = EuclideanGeometry.angle 0 b c := by
    simp only [dihedral, EuclideanGeometry.angle, vsub_eq_sub, zero_sub, hE]
    rw [show A - B = -(B - A) by abel, show C - B = (C - A) - (B - A) by abel, perpTo_neg,
      perpTo_sub (D - A) (C - A) (B - A)]
  have h3 : dihedral C F A B = EuclideanGeometry.angle 0 c b := by
    simp only [dihedral, EuclideanGeometry.angle, vsub_eq_sub, zero_sub, hF]
    rw [show A - C = -(C - A) by abel, show B - C = (B - A) - (C - A) by abel, perpTo_neg,
      perpTo_sub (D - A) (B - A) (C - A)]
  have := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := (0 : Space)) (p₂ := b) c hB
  rw [EuclideanGeometry.angle_comm b c 0, EuclideanGeometry.angle_comm c 0 b] at this
  rw [h1, h2, h3]
  linarith

/-- the dihedral angle by the inner products of `e = Q - P`, `a = R - P`, `b = S - P` -/
theorem dihedral_eq (P Q R S : Space) :
    dihedral P Q R S = arccos ((inner ℝ (R - P) (S - P) -
      inner ℝ (R - P) (Q - P) * inner ℝ (S - P) (Q - P) / inner ℝ (Q - P) (Q - P)) /
      √((inner ℝ (R - P) (R - P) - inner ℝ (R - P) (Q - P) * inner ℝ (R - P) (Q - P) / inner ℝ (Q - P) (Q - P)) *
        (inner ℝ (S - P) (S - P) - inner ℝ (S - P) (Q - P) * inner ℝ (S - P) (Q - P) /
          inner ℝ (Q - P) (Q - P)))) := by
  unfold dihedral InnerProductGeometry.angle
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, ← Real.sqrt_mul real_inner_self_nonneg, inner_perpTo,
    inner_perpTo, inner_perpTo]

/-- `n / √d` for the parts `E` (edge), `a`, `b` (witnesses) in rational frame coordinates -/
def cosNQ (hex : Bool) (E a b : Q3) : ℚ := gramQ hex a b - gramQ hex a E * gramQ hex b E / gramQ hex E E

def cosDQ (hex : Bool) (E a b : Q3) : ℚ :=
  (gramQ hex a a - gramQ hex a E * gramQ hex a E / gramQ hex E E) *
    (gramQ hex b b - gramQ hex b E * gramQ hex b E / gramQ hex E E)

theorem dihedral_framePt (hex : Bool) (p q r s : Q3) :
    dihedral (framePt hex p) (framePt hex q) (framePt hex r) (framePt hex s) =
      arccos ((cosNQ hex (q - p) (r - p) (s - p) : ℝ) / √(cosDQ hex (q - p) (r - p) (s - p) : ℝ)) := by
  rw [dihedral_eq, ← framePt_sub, ← framePt_sub, ← framePt_sub]
  simp only [inner_framePt, cosNQ, cosDQ]
  push_cast
  rfl

/-! ## Rows: rational data -/

namespace Row

variable (r : Row)

/-- the rational coordinates of corner `i` -/
def cq (i : ℕ) : Q3 := r.corners.getD i 0

theorem pt_eq (i : ℕ) : r.pt i = framePt r.hex (r.cq i) := rfl

/-- the squared length of edge `e` -/
def lenQ (e : ℕ) : ℚ :=
  gramQ r.hex (r.cq (r.edge e).1 - r.cq (r.edge e).2.1) (r.cq (r.edge e).1 - r.cq (r.edge e).2.1)

/-- the numerator and the squared denominator of the cosine of the dihedral angle at edge `e` -/
def cosN (e : ℕ) : ℚ :=
  cosNQ r.hex (r.cq (r.edge e).2.1 - r.cq (r.edge e).1) (r.cq (r.edge e).2.2.1 - r.cq (r.edge e).1)
    (r.cq (r.edge e).2.2.2 - r.cq (r.edge e).1)

def cosD (e : ℕ) : ℚ :=
  cosDQ r.hex (r.cq (r.edge e).2.1 - r.cq (r.edge e).1) (r.cq (r.edge e).2.2.1 - r.cq (r.edge e).1)
    (r.cq (r.edge e).2.2.2 - r.cq (r.edge e).1)

theorem len_eq (e : ℕ) : r.len e = √(r.lenQ e : ℝ) := by
  rw [len, dist_eq_norm, norm_eq_sqrt_real_inner, pt_eq, pt_eq, ← framePt_sub, inner_framePt]
  rfl

theorem ang_eq (e : ℕ) : r.ang e = arccos ((r.cosN e : ℝ) / √(r.cosD e : ℝ)) := by
  rw [ang, pt_eq, pt_eq, pt_eq, pt_eq, dihedral_framePt]
  rfl

/-- the length of edge `e` in the form `q √m` -/
theorem len_nf (e : ℕ) (q m : ℚ) (h : r.lenQ e = q ^ 2 * m ∧ 0 ≤ q) : r.len e = q * √(m : ℝ) := by
  rw [len_eq, h.1]
  push_cast
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by exact_mod_cast h.2)]

/-- the dihedral angle at edge `e` as `arccos (n / √d)` -/
theorem ang_nf (e : ℕ) (n d : ℚ) (h : r.cosN e = n ∧ r.cosD e = d) : r.ang e = arccos ((n : ℝ) / √(d : ℝ)) := by
  rw [ang_eq, h.1, h.2]

end Row

/-! ## Cosines `n / √d` and their arccosines -/

section Cos

variable {n d m e : ℚ}

theorem div_sqrt_sq (hd : 0 < d) : ((n : ℝ) / √(d : ℝ)) ^ 2 = (n : ℝ) ^ 2 / d := by
  rw [div_pow, Real.sq_sqrt (by exact_mod_cast hd.le)]

theorem div_sqrt_le_one (hd : 0 < d) (h : n ^ 2 ≤ d) : -1 ≤ (n : ℝ) / √(d : ℝ) ∧ (n : ℝ) / √(d : ℝ) ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs := div_sqrt_sq (n := n) hd
  have h1 : ((n : ℝ) / √(d : ℝ)) ^ 2 ≤ 1 := by
    rw [hs, div_le_one hd']; exact_mod_cast h
  constructor <;> nlinarith [sq_nonneg ((n : ℝ) / √(d : ℝ) + 1), sq_nonneg ((n : ℝ) / √(d : ℝ) - 1)]

theorem div_sqrt_mul :
    ((n : ℝ) / √(d : ℝ)) * ((m : ℝ) / √(e : ℝ)) = (n * m : ℝ) / (√(d : ℝ) * √(e : ℝ)) := by
  rw [div_mul_div_comm]

theorem sign_div_sqrt (hd : 0 < d) (he : 0 < e) :
    0 ≤ ((n : ℝ) / √(d : ℝ)) * ((m : ℝ) / √(e : ℝ)) ↔ 0 ≤ n * m := by
  rw [div_sqrt_mul]
  have hp : 0 < √(d : ℝ) * √(e : ℝ) := by
    apply mul_pos <;> apply Real.sqrt_pos.mpr <;> exact_mod_cast (by assumption)
  rw [div_nonneg_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact_mod_cast h
    · exact absurd h (not_le.mpr hp)
  · intro h; left; exact ⟨by exact_mod_cast h, hp.le⟩

/-- two reals with equal squares and a non-negative product are equal -/
theorem eq_of_sq_eq_of_mul_nonneg {x y : ℝ} (h : x ^ 2 = y ^ 2) (hs : 0 ≤ x * y) : x = y := by
  have : (x - y) * (x + y) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · linarith
  · have hy : y = -x := by linarith
    subst hy
    have : x = 0 := by nlinarith [sq_nonneg x]
    subst this; ring

theorem cos_eq_of (h : n ^ 2 * e = m ^ 2 * d ∧ 0 ≤ n * m ∧ 0 < d ∧ 0 < e) :
    (n : ℝ) / √(d : ℝ) = (m : ℝ) / √(e : ℝ) := by
  obtain ⟨h1, h2, hd, he⟩ := h
  apply eq_of_sq_eq_of_mul_nonneg
  · rw [div_sqrt_sq hd, div_sqrt_sq he]
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    rw [div_eq_div_iff hd' he']
    exact_mod_cast h1
  · exact (sign_div_sqrt hd he).mpr h2

theorem sq_eq_of_cos_eq (hd : 0 < d) (he : 0 < e) (h : (n : ℝ) / √(d : ℝ) = (m : ℝ) / √(e : ℝ)) :
    n ^ 2 * e = m ^ 2 * d ∧ 0 ≤ n * m := by
  constructor
  · have := congrArg (· ^ 2) h
    simp only [div_sqrt_sq hd, div_sqrt_sq he] at this
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    rw [div_eq_div_iff hd' he'] at this
    exact_mod_cast this
  · rw [← sign_div_sqrt hd he, h]; exact mul_self_nonneg _

/-- equal angles -/
theorem arccos_eq_of (h : n ^ 2 * e = m ^ 2 * d ∧ 0 ≤ n * m ∧ 0 < d ∧ 0 < e) :
    arccos ((n : ℝ) / √(d : ℝ)) = arccos ((m : ℝ) / √(e : ℝ)) := by
  rw [cos_eq_of h]

/-- supplementary angles -/
theorem arccos_supp_of (h : n ^ 2 * e = m ^ 2 * d ∧ n * m ≤ 0 ∧ 0 < d ∧ 0 < e) :
    arccos ((n : ℝ) / √(d : ℝ)) = π - arccos ((m : ℝ) / √(e : ℝ)) := by
  obtain ⟨h1, h2, hd, he⟩ := h
  have := cos_eq_of (n := n) (m := -m) (d := d) (e := e) ⟨by rw [neg_sq]; exact h1, by linarith, hd, he⟩
  rw [this, ← Real.arccos_neg]
  push_cast
  rw [neg_div]

theorem sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- the right angle -/
theorem arccos_pi_div_two_of (h : n = 0) : arccos ((n : ℝ) / √(d : ℝ)) = π / 2 := by
  rw [h]; simp

theorem arccos_pi_div_three_of (h : 4 * n ^ 2 = d ∧ 0 < n) : arccos ((n : ℝ) / √(d : ℝ)) = π / 3 := by
  have hd : 0 < d := by nlinarith [h.2]
  have := cos_eq_of (n := n) (m := 1) (d := d) (e := 4) ⟨by linarith [h.1], by linarith [h.2], hd, by norm_num⟩
  have e2 : ((1 : ℚ) : ℝ) / √((4 : ℚ) : ℝ) = Real.cos (π / 3) := by
    rw [Real.cos_pi_div_three]; push_cast; rw [sqrt_four]
  rw [this, e2, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

theorem arccos_two_pi_div_three_of (h : 4 * n ^ 2 = d ∧ n < 0) :
    arccos ((n : ℝ) / √(d : ℝ)) = 2 * π / 3 := by
  have hd : 0 < d := by nlinarith [h.2]
  have := cos_eq_of (n := n) (m := -1) (d := d) (e := 4) ⟨by linarith [h.1], by linarith [h.2], hd, by norm_num⟩
  have e2 : ((-1 : ℚ) : ℝ) / √((4 : ℚ) : ℝ) = -Real.cos (π / 3) := by
    rw [Real.cos_pi_div_three]; push_cast; rw [sqrt_four]; ring
  rw [this, e2, Real.arccos_neg, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  ring

theorem arccos_pi_div_four_of (h : 2 * n ^ 2 = d ∧ 0 < n) : arccos ((n : ℝ) / √(d : ℝ)) = π / 4 := by
  have hd : 0 < d := by nlinarith [h.2]
  have := cos_eq_of (n := n) (m := 1) (d := d) (e := 2) ⟨by linarith [h.1], by linarith [h.2], hd, by norm_num⟩
  rw [this]
  have e2 : ((1 : ℚ) : ℝ) / √((2 : ℚ) : ℝ) = Real.cos (π / 4) := by
    rw [Real.cos_pi_div_four]; push_cast
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  rw [e2, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

theorem arccos_three_pi_div_four_of (h : 2 * n ^ 2 = d ∧ n < 0) :
    arccos ((n : ℝ) / √(d : ℝ)) = 3 * π / 4 := by
  have hd : 0 < d := by nlinarith [h.2]
  have := cos_eq_of (n := n) (m := -1) (d := d) (e := 2) ⟨by linarith [h.1], by linarith [h.2], hd, by norm_num⟩
  rw [this]
  have e2 : ((-1 : ℚ) : ℝ) / √((2 : ℚ) : ℝ) = -Real.cos (π / 4) := by
    rw [Real.cos_pi_div_four]; push_cast
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  rw [e2, Real.arccos_neg, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  ring

/-- complementary angles -/
theorem arccos_comp_of (h : 0 ≤ n ∧ 0 ≤ m ∧ 0 < d ∧ 0 < e ∧ n ^ 2 / d + m ^ 2 / e = 1) :
    arccos ((n : ℝ) / √(d : ℝ)) + arccos ((m : ℝ) / √(e : ℝ)) = π / 2 := by
  obtain ⟨hn, hm, hd, he, h1⟩ := h
  have hx : 0 ≤ (n : ℝ) / √(d : ℝ) := div_nonneg (by exact_mod_cast hn) (Real.sqrt_nonneg _)
  have hy : 0 ≤ (m : ℝ) / √(e : ℝ) := div_nonneg (by exact_mod_cast hm) (Real.sqrt_nonneg _)
  have hs : ((n : ℝ) / √(d : ℝ)) ^ 2 + ((m : ℝ) / √(e : ℝ)) ^ 2 = 1 := by
    rw [div_sqrt_sq hd, div_sqrt_sq he]; exact_mod_cast h1
  have hy' : √(1 - ((n : ℝ) / √(d : ℝ)) ^ 2) = (m : ℝ) / √(e : ℝ) := by
    rw [show 1 - ((n : ℝ) / √(d : ℝ)) ^ 2 = ((m : ℝ) / √(e : ℝ)) ^ 2 by linarith, Real.sqrt_sq hy]
  rw [Real.arccos_eq_arcsin hx, hy', Real.arccos_eq_pi_div_two_sub_arcsin]
  ring

/-- `2 x + y = π` (`x ≤ π / 2`) -/
theorem arccos_dbl_of (h : 0 ≤ n ∧ n ^ 2 ≤ d ∧ 0 < d ∧ 0 < e ∧ m ^ 2 = (1 - 2 * n ^ 2 / d) ^ 2 * e ∧
    0 ≤ m * (1 - 2 * n ^ 2 / d)) :
    arccos ((m : ℝ) / √(e : ℝ)) = π - 2 * arccos ((n : ℝ) / √(d : ℝ)) := by
  obtain ⟨hn, hnd, hd, he, h1, h2⟩ := h
  set x := (n : ℝ) / √(d : ℝ)
  have hx := div_sqrt_le_one hd hnd
  have hx0 : 0 ≤ x := div_nonneg (by exact_mod_cast hn) (Real.sqrt_nonneg _)
  have hk : (m : ℝ) / √(e : ℝ) = 1 - 2 * x ^ 2 := by
    have := cos_eq_of (n := m) (m := 1 - 2 * n ^ 2 / d) (d := e) (e := 1)
      ⟨by rw [h1]; ring, by linarith, he, by norm_num⟩
    rw [this]; push_cast; rw [Real.sqrt_one, div_one, div_sqrt_sq hd]; ring
  have hθ : arccos x ≤ π / 2 := Real.arccos_le_pi_div_two.mpr hx0
  have hc : Real.cos (π - 2 * arccos x) = 1 - 2 * x ^ 2 := by
    rw [Real.cos_pi_sub, Real.cos_two_mul, Real.cos_arccos hx.1 hx.2]; ring
  rw [hk, ← hc, Real.arccos_cos (by linarith) (by linarith [Real.arccos_nonneg x])]

/-- `y = 2 π - 2 x` (`x ≥ π / 2`) -/
theorem arccos_dbl2_of (h : n ≤ 0 ∧ n ^ 2 ≤ d ∧ 0 < d ∧ 0 < e ∧ m ^ 2 = (2 * n ^ 2 / d - 1) ^ 2 * e ∧
    0 ≤ m * (2 * n ^ 2 / d - 1)) :
    arccos ((m : ℝ) / √(e : ℝ)) = 2 * π - 2 * arccos ((n : ℝ) / √(d : ℝ)) := by
  obtain ⟨hn, hnd, hd, he, h1, h2⟩ := h
  set x := (n : ℝ) / √(d : ℝ)
  have hx := div_sqrt_le_one hd hnd
  have hx0 : x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn) (Real.sqrt_nonneg _)
  have hk : (m : ℝ) / √(e : ℝ) = 2 * x ^ 2 - 1 := by
    have := cos_eq_of (n := m) (m := 2 * n ^ 2 / d - 1) (d := e) (e := 1)
      ⟨by rw [h1]; ring, by linarith, he, by norm_num⟩
    rw [this]; push_cast; rw [Real.sqrt_one, div_one, div_sqrt_sq hd]; ring
  have hθ : π / 2 ≤ arccos x := by
    by_contra hc
    exact absurd (Real.arccos_lt_pi_div_two.mp (lt_of_not_ge hc)) (not_lt.mpr hx0)
  have hc : Real.cos (2 * π - 2 * arccos x) = 2 * x ^ 2 - 1 := by
    rw [show 2 * π - 2 * arccos x = -(2 * arccos x) + 2 * π by ring, Real.cos_add_two_pi, Real.cos_neg,
      Real.cos_two_mul, Real.cos_arccos hx.1 hx.2]
  rw [hk, ← hc, Real.arccos_cos (by linarith [Real.arccos_le_pi x]) (by linarith)]

/-! ### Negations -/

theorem arccos_ne_of (h : ¬ (n ^ 2 * e = m ^ 2 * d ∧ 0 ≤ n * m) ∧ 0 < d ∧ 0 < e ∧ n ^ 2 ≤ d ∧ m ^ 2 ≤ e) :
    arccos ((n : ℝ) / √(d : ℝ)) ≠ arccos ((m : ℝ) / √(e : ℝ)) := by
  obtain ⟨h0, hd, he, hnd, hme⟩ := h
  intro hc
  have hx := div_sqrt_le_one hd hnd
  have hy := div_sqrt_le_one he hme
  exact h0 (sq_eq_of_cos_eq hd he (Real.arccos_injOn ⟨hx.1, hx.2⟩ ⟨hy.1, hy.2⟩ hc))

theorem arccos_ne_supp_of (h : ¬ (n ^ 2 * e = m ^ 2 * d ∧ n * m ≤ 0) ∧ 0 < d ∧ 0 < e ∧ n ^ 2 ≤ d ∧ m ^ 2 ≤ e) :
    arccos ((n : ℝ) / √(d : ℝ)) ≠ π - arccos ((m : ℝ) / √(e : ℝ)) := by
  obtain ⟨h0, hd, he, hnd, hme⟩ := h
  intro hc
  rw [← Real.arccos_neg, ← neg_div, ← Rat.cast_neg] at hc
  have hx := div_sqrt_le_one hd hnd
  have hy := div_sqrt_le_one (n := -m) he (by rwa [neg_sq])
  obtain ⟨h1, h2⟩ := sq_eq_of_cos_eq hd he (Real.arccos_injOn ⟨hx.1, hx.2⟩ ⟨hy.1, hy.2⟩ hc)
  exact h0 ⟨by rw [neg_sq] at h1; exact h1, by linarith⟩

theorem arccos_ne_pi_div_two_of (h : n ≠ 0 ∧ 0 < d) : arccos ((n : ℝ) / √(d : ℝ)) ≠ π / 2 := by
  intro hc
  rw [Real.arccos_eq_pi_div_two] at hc
  have hs : (0 : ℝ) < √(d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast h.2)
  rw [div_eq_zero_iff] at hc
  rcases hc with hc | hc
  · exact h.1 (by exact_mod_cast hc)
  · exact hs.ne' hc

theorem arccos_ne_comp_of (h : ¬ (0 ≤ n ∧ 0 ≤ m ∧ n ^ 2 / d + m ^ 2 / e = 1) ∧ 0 < d ∧ 0 < e ∧ n ^ 2 ≤ d ∧
    m ^ 2 ≤ e) : arccos ((n : ℝ) / √(d : ℝ)) + arccos ((m : ℝ) / √(e : ℝ)) ≠ π / 2 := by
  obtain ⟨h0, hd, he, hnd, hme⟩ := h
  intro hc
  set x := (n : ℝ) / √(d : ℝ)
  set y := (m : ℝ) / √(e : ℝ)
  have hx := div_sqrt_le_one hd hnd
  have hy := div_sqrt_le_one he hme
  have ey : y = Real.sin (arccos x) := by
    rw [← Real.cos_pi_div_two_sub, show π / 2 - arccos x = arccos y by linarith, Real.cos_arccos hy.1 hy.2]
  have ex : x = Real.sin (arccos y) := by
    rw [← Real.cos_pi_div_two_sub, show π / 2 - arccos y = arccos x by linarith, Real.cos_arccos hx.1 hx.2]
  rw [Real.sin_arccos] at ey ex
  have hy0 : 0 ≤ y := ey ▸ Real.sqrt_nonneg _
  have hx0 : 0 ≤ x := ex ▸ Real.sqrt_nonneg _
  have hsq : x ^ 2 + y ^ 2 = 1 := by
    have : y ^ 2 = 1 - x ^ 2 := by
      rw [ey, Real.sq_sqrt (by nlinarith [hx.1, hx.2])]
    linarith
  apply h0
  refine ⟨?_, ?_, ?_⟩
  · have : (0 : ℝ) ≤ n := by
      by_contra hn; replace hn := lt_of_not_ge hn
      exact absurd hx0 (not_le.mpr (div_neg_of_neg_of_pos hn (Real.sqrt_pos.mpr (by exact_mod_cast hd))))
    exact_mod_cast this
  · have : (0 : ℝ) ≤ m := by
      by_contra hm; replace hm := lt_of_not_ge hm
      exact absurd hy0 (not_le.mpr (div_neg_of_neg_of_pos hm (Real.sqrt_pos.mpr (by exact_mod_cast he))))
    exact_mod_cast this
  · have := hsq
    simp only [x, y, div_sqrt_sq hd, div_sqrt_sq he] at this
    exact_mod_cast this

end Cos

/-! ## Square roots in the form `q √m` -/

theorem ne_of_sq_ne {x y : ℝ} (_hx : 0 ≤ x) (_hy : 0 ≤ y) (h : x ^ 2 ≠ y ^ 2) : x ≠ y := by
  rintro rfl; exact h rfl

theorem hyp_nf (q₁ m₁ q₂ m₂ q m : ℚ) (h : q₁ ^ 2 * m₁ + q₂ ^ 2 * m₂ = q ^ 2 * m ∧ 0 ≤ m₁ ∧ 0 ≤ m₂ ∧ 0 ≤ q) :
    √(((q₁ : ℝ) * √(m₁ : ℝ)) ^ 2 + ((q₂ : ℝ) * √(m₂ : ℝ)) ^ 2) = (q : ℝ) * √(m : ℝ) := by
  obtain ⟨h1, hm1, hm2, hq⟩ := h
  rw [mul_pow, mul_pow, Real.sq_sqrt (by exact_mod_cast hm1), Real.sq_sqrt (by exact_mod_cast hm2)]
  have : ((q₁ : ℝ) ^ 2 * m₁ + q₂ ^ 2 * m₂) = (q : ℝ) ^ 2 * m := by exact_mod_cast h1
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by exact_mod_cast hq)]

/-! ## True edges -/

namespace Row

variable (r : Row)

/-- the corners of the row as points of space -/
def cornerSet : Set Space := {z | ∃ v ∈ r.corners, z = framePt r.hex v}

/-- the normal of the plane through corners `P, Q, R`, oriented so that all corners lie on its non-positive side
when the plane supports them -/
def nrm (P Q R : ℕ) : Q3 :=
  if r.corners.all (fun x => decide (dotQ (crossQ (r.cq Q - r.cq P) (r.cq R - r.cq P)) (x - r.cq P) ≤ 0)) then
    crossQ (r.cq Q - r.cq P) (r.cq R - r.cq P) else -crossQ (r.cq Q - r.cq P) (r.cq R - r.cq P)

/-- **the rational check that edge `e` is a true edge with its two facets** -/
def edgeOK (e : ℕ) : Bool :=
  decide ((r.edge e).1 < r.corners.length) && decide ((r.edge e).2.1 < r.corners.length) &&
  decide ((r.edge e).2.2.1 < r.corners.length) && decide ((r.edge e).2.2.2 < r.corners.length) &&
  decide (r.lenQ e ≠ 0) &&
  r.corners.all (fun x =>
    decide (dotQ (r.nrm (r.edge e).1 (r.edge e).2.1 (r.edge e).2.2.1) (x - r.cq (r.edge e).1) ≤ 0) &&
    decide (dotQ (r.nrm (r.edge e).1 (r.edge e).2.1 (r.edge e).2.2.2) (x - r.cq (r.edge e).1) ≤ 0)) &&
  decide (dotQ (r.nrm (r.edge e).1 (r.edge e).2.1 (r.edge e).2.2.1)
    (r.cq (r.edge e).2.2.2 - r.cq (r.edge e).1) < 0) &&
  decide (dotQ (r.nrm (r.edge e).1 (r.edge e).2.1 (r.edge e).2.2.2)
    (r.cq (r.edge e).2.2.1 - r.cq (r.edge e).1) < 0)

theorem pt_mem_cornerSet {i : ℕ} (hi : i < r.corners.length) : r.pt i ∈ r.cornerSet :=
  ⟨r.corners[i], List.getElem_mem hi, by rw [pt_eq, cq, List.getD_eq_getElem _ _ hi]⟩

theorem dot_nrm_self (P Q R : ℕ) : dotQ (r.nrm P Q R) (r.cq Q - r.cq P) = 0 ∧
    dotQ (r.nrm P Q R) (r.cq R - r.cq P) = 0 := by
  unfold nrm
  split_ifs <;> simp only [dotQ, crossQ, Pi.neg_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> constructor <;> ring

theorem inner_dual_sub (ν : Q3) (i j : ℕ) :
    inner ℝ (dualPt r.hex ν) (r.pt i - r.pt j) = (dotQ ν (r.cq i - r.cq j) : ℝ) := by
  rw [pt_eq, pt_eq, ← framePt_sub, inner_dualPt]

theorem hull_le (ν : Q3) (P : ℕ) (h : ∀ x ∈ r.corners, dotQ ν (x - r.cq P) ≤ 0) :
    ∀ X ∈ convexHull ℝ r.cornerSet, inner ℝ (dualPt r.hex ν) (X - r.pt P) ≤ 0 := by
  intro X hX
  have hf : IsLinearMap ℝ (fun z => inner ℝ (dualPt r.hex ν) z) :=
    ⟨fun x y => inner_add_right _ _ _, fun c x => real_inner_smul_right _ _ _⟩
  have := hull_sub_le hf (U := r.cornerSet) (W := {r.pt P}) (c := 0) (by
    rintro u ⟨v, hv, rfl⟩ w rfl
    rw [← inner_sub_right, pt_eq, ← framePt_sub, inner_dualPt]
    exact_mod_cast h v hv) X hX (r.pt P) (subset_convexHull ℝ _ rfl)
  rwa [inner_sub_right]

/-- **soundness of the edge check** -/
theorem isEdgeOf_of (e : ℕ) (h : r.edgeOK e = true) :
    IsEdgeOf (convexHull ℝ r.cornerSet) (r.pt (r.edge e).1) (r.pt (r.edge e).2.1) (r.pt (r.edge e).2.2.1)
      (r.pt (r.edge e).2.2.2) := by
  simp only [edgeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hP, hQ⟩, hR⟩, hS⟩, hlen⟩, hall⟩, hSn⟩, hRm⟩ := h
  set P := (r.edge e).1
  set Q := (r.edge e).2.1
  set R := (r.edge e).2.2.1
  set S := (r.edge e).2.2.2
  refine ⟨subset_convexHull ℝ _ (r.pt_mem_cornerSet hP), subset_convexHull ℝ _ (r.pt_mem_cornerSet hQ),
    subset_convexHull ℝ _ (r.pt_mem_cornerSet hR), subset_convexHull ℝ _ (r.pt_mem_cornerSet hS), ?_,
    dualPt r.hex (r.nrm P Q R), dualPt r.hex (r.nrm P Q S), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hPQ
    apply hlen
    have h0 : r.len e = 0 := by rw [len, hPQ, dist_self]
    rw [len_eq, Real.sqrt_eq_zero'] at h0
    have h1 : 0 ≤ r.lenQ e := by
      have := real_inner_self_nonneg (x := r.pt P - r.pt Q)
      rw [pt_eq, pt_eq, ← framePt_sub, inner_framePt] at this
      exact_mod_cast this
    exact le_antisymm (by exact_mod_cast h0) h1
  · rw [inner_dual_sub, (r.dot_nrm_self P Q R).1]; simp
  · rw [inner_dual_sub, (r.dot_nrm_self P Q R).2]; simp
  · rw [inner_dual_sub, (r.dot_nrm_self P Q S).1]; simp
  · rw [inner_dual_sub, (r.dot_nrm_self P Q S).2]; simp
  · intro X hX
    exact ⟨r.hull_le _ P (fun x hx => (hall x hx).1) X hX, r.hull_le _ P (fun x hx => (hall x hx).2) X hX⟩
  · rw [inner_dual_sub]; exact_mod_cast hSn
  · rw [inner_dual_sub]; exact_mod_cast hRm

end Row

end GoldbergRevisited
