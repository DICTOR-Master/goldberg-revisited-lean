module

public import GoldbergRevisited.Tiling
public import GoldbergRevisited.TableTheorems

@[expose] public section

/-!
# Goldberg's counts: `n` copies fill a named region

`RCert.filledBy`: a checked region certificate (decided in the kernel) gives `FilledBy P n R` — `n` isometric copies of
the piece `P` with pairwise disjoint interiors whose union is exactly the region `R`, a parallelepiped or a
triangular prism.

The certificate lives in the rational frame of the row (`framePt`; Cartesian, or the frame of the equilateral prism
of the 1974 entries, whose Gram form is rational). It lists `n` rational motions `x ↦ A x + t` that keep the Gram
form, the region by a corner `o` and three edges `b 0, b 1, b 2`, separating normals and tetrahedra on the corners of
the piece. The checks: every corner of every copy lies in the region (its coordinates along the edges, computed with
the dual vectors, are in range); any two copies are separated by a plane; the tetrahedra of each copy are separated;
and the volumes of all the tetrahedra add up to the volume of the region (`det` for a parallelepiped, `det / 2` for
a prism).

Proof. The copies lie in the region (convexity) and meet in null sets (separating planes), so their interiors are
disjoint and the volume of their union is the sum of their volumes, at least the volume of the region. The union is
closed, so the rest of the region is relatively open and null; a convex body is the closure of its interior, so the
rest is empty. The volume of the prism is at most half that of the parallelepiped on the same edges: the prism and
its point reflection through the centre lie in the parallelepiped and meet in a plane.
-/

namespace GoldbergRevisited

open Set MeasureTheory
open scoped Pointwise

/-! ## The frame as a linear equivalence -/

/-- the linear map of the frame: Cartesian, or the frame of the equilateral prism -/
noncomputable def frameLin (hex : Bool) : Space →ₗ[ℝ] Space :=
  colMap !₂[1, 0, 0] (if hex then !₂[1 / 2, √3 / 2, 0] else !₂[0, 1, 0]) !₂[0, 0, 1]

theorem det_frameLin (hex : Bool) : LinearMap.det (frameLin hex) ≠ 0 := by
  rw [frameLin, det_colMap]
  cases hex <;> simp [rdet]

/-- the frame as a continuous linear equivalence of space -/
noncomputable def frameL (hex : Bool) : Space ≃L[ℝ] Space :=
  (LinearMap.equivOfDetNeZero (frameLin hex) (det_frameLin hex)).toContinuousLinearEquiv

theorem frameL_apply (hex : Bool) (z : Space) : frameL hex z = frameLin hex z := rfl

theorem frameL_toSp (hex : Bool) (u : Q3) : frameL hex (toSp u) = framePt hex u := by
  rw [frameL_apply, frameLin, colMap_apply]
  cases hex <;> ext i <;> fin_cases i <;> simp [framePt] <;> ring

/-- the Gram form of the frame on real coordinates -/
noncomputable def gramR (hex : Bool) (a b : Space) : ℝ :=
  if hex then a 0 * b 0 + (a 0 * b 1 + a 1 * b 0) / 2 + a 1 * b 1 + a 2 * b 2 else a 0 * b 0 + a 1 * b 1 + a 2 * b 2

theorem inner_frameL (hex : Bool) (a b : Space) : inner ℝ (frameL hex a) (frameL hex b) = gramR hex a b := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [frameL_apply, frameL_apply, frameLin, colMap_apply, colMap_apply]
  cases hex
  · simp [gramR, PiLp.inner_apply, Fin.sum_univ_three]; ring
  · simp [gramR, PiLp.inner_apply, Fin.sum_univ_three]
    linear_combination (a 1 * b 1 / 4) * h3

/-- the corners of a rational list placed in the frame -/
def frameSet (hex : Bool) (L : List Q3) : Set Space := {z | ∃ v ∈ L, z = framePt hex v}

theorem image_hullL (hex : Bool) (L : List Q3) : frameL hex '' hullL L = convexHull ℝ (frameSet hex L) := by
  rw [hullL]
  refine Eq.trans (LinearMap.image_convexHull ((frameL hex : Space →L[ℝ] Space) : Space →ₗ[ℝ] Space)
    (cornerSet L)) ?_
  congr 1
  ext z
  simp only [cornerSet, frameSet, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, frameL_toSp hex v⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨toSp v, ⟨v, hv, rfl⟩, frameL_toSp hex v⟩

/-! ## Motions keeping the Gram form -/

namespace Mot

/-- column `j` of `A` -/
def colQ (M : Mot) (j : Fin 3) : Q3 := fun i => M.A i j

/-- the unit vector `j` -/
def eQ (j : Fin 3) : Q3 := fun i => if i = j then 1 else 0

/-- `A` keeps the Gram form of the frame -/
def gortho (hex : Bool) (M : Mot) : Bool :=
  (List.finRange 3).all fun j => (List.finRange 3).all fun k =>
    gramQ hex (M.colQ j) (M.colQ k) == gramQ hex (eQ j) (eQ k)

theorem gramR_linR (hex : Bool) (M : Mot) (h : M.gortho hex = true) (y : Space) :
    gramR hex (M.linR y) (M.linR y) = gramR hex y y := by
  simp only [gortho, List.all_eq_true, List.mem_finRange, beq_iff_eq, forall_const] at h
  have e : ∀ j k : Fin 3, ((gramQ hex (M.colQ j) (M.colQ k) : ℚ) : ℝ) = ((gramQ hex (eQ j) (eQ k) : ℚ) : ℝ) :=
    fun j k => by rw [h j k]
  have e00 := e 0 0; have e01 := e 0 1; have e02 := e 0 2
  have e10 := e 1 0; have e11 := e 1 1; have e12 := e 1 2
  have e20 := e 2 0; have e21 := e 2 1; have e22 := e 2 2
  cases hex <;>
  · simp only [gramQ, colQ, eQ, Bool.false_eq_true, ite_true, ite_false] at e00 e01 e02 e10 e11 e12 e20 e21 e22
    push_cast at e00 e01 e02 e10 e11 e12 e20 e21 e22
    simp only [gramR, linR_apply, Bool.false_eq_true, ite_true, ite_false]
    norm_num at e00 e01 e02 e10 e11 e12 e20 e21 e22
    linear_combination (y 0 * y 0) * e00 + (y 0 * y 1) * e01 + (y 0 * y 2) * e02 + (y 1 * y 0) * e10 +
      (y 1 * y 1) * e11 + (y 1 * y 2) * e12 + (y 2 * y 0) * e20 + (y 2 * y 1) * e21 + (y 2 * y 2) * e22

/-- the linear part in space: the frame, `A`, the frame back -/
noncomputable def flin (hex : Bool) (M : Mot) : Space →ₗ[ℝ] Space :=
  (frameL hex).toLinearMap ∘ₗ M.linR ∘ₗ (frameL hex).symm.toLinearMap

theorem norm_flin (hex : Bool) (M : Mot) (h : M.gortho hex = true) (x : Space) : ‖M.flin hex x‖ = ‖x‖ := by
  obtain ⟨y, rfl⟩ := (frameL hex).surjective x
  have hx : M.flin hex (frameL hex y) = frameL hex (M.linR y) := by
    simp [flin]
  rw [hx, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_frameL, inner_frameL, gramR_linR hex M h]

/-- the motion in space: an isometry -/
noncomputable def fmotion (hex : Bool) (M : Mot) (h : M.gortho hex = true) : Space ≃ᵃⁱ[ℝ] Space :=
  (LinearIsometry.toLinearIsometryEquiv ⟨M.flin hex, fun z => M.norm_flin hex h z⟩ rfl).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ Space (framePt hex M.t))

theorem fmotion_framePt (hex : Bool) (M : Mot) (h : M.gortho hex = true) (v : Q3) :
    M.fmotion hex h (framePt hex v) = framePt hex (M.apQ v) := by
  have hl : M.linR (toSp v) + toSp M.t = toSp (M.apQ v) := by
    ext i; simp only [PiLp.add_apply, linR_apply, toSp_apply, apQ]; push_cast; ring
  show framePt hex M.t + M.flin hex (framePt hex v) = framePt hex (M.apQ v)
  rw [← frameL_toSp, ← frameL_toSp, ← frameL_toSp, ← hl, map_add, add_comm]
  simp [flin]

theorem image_frameSet (hex : Bool) (M : Mot) (h : M.gortho hex = true) (L : List Q3) :
    M.fmotion hex h '' frameSet hex L = frameSet hex (L.map M.apQ) := by
  ext z
  simp only [frameSet, mem_image, mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨M.apQ v, ⟨v, hv, rfl⟩, (fmotion_framePt hex M h v)⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨framePt hex v, ⟨v, hv, rfl⟩, fmotion_framePt hex M h v⟩

end Mot

/-! ## The certificate -/

/-- a region certificate: `mots.length` copies of the piece with corners `corners` (in the frame `hex`) fill the
parallelepiped (`par = true`) or the triangular prism (`par = false`) at `o` with edges `b 0, b 1, b 2` -/
structure RCert where
  hex : Bool
  corners : List Q3
  mots : List Mot
  par : Bool
  o : Q3
  b : Fin 3 → Q3
  normals : List Q3
  tets : List (ℕ × ℕ × ℕ × ℕ)

namespace RCert

variable (c : RCert)

/-- the corners of copy `k` -/
def copyL (k : Fin c.mots.length) : List Q3 := c.corners.map c.mots[k].apQ

def D : ℚ := det3Q (c.b 0) (c.b 1) (c.b 2)

def dual (r : Fin 3) : Q3 := crossQ (c.b (r + 1)) (c.b (r + 2))

/-- coordinate `r` of `z` along the edges, times `D` -/
def crd (z : Q3) (r : Fin 3) : ℚ := dotQ (c.dual r) z - dotQ (c.dual r) c.o

/-- the inequalities of the region (`p = true`: parallelepiped; `p = false`: prism) on coordinates -/
def inR (p : Bool) (a : Fin 3 → ℚ) (K : ℚ) : Bool :=
  decide (0 ≤ a 0) && decide (0 ≤ a 1) && decide (0 ≤ a 2) && decide (a 2 ≤ K) &&
    (if p then decide (a 0 ≤ K) && decide (a 1 ≤ K) else decide (a 0 + a 1 ≤ K))

def tetPts (L : List Q3) (t : ℕ × ℕ × ℕ × ℕ) : List Q3 :=
  [L.getD t.1 0, L.getD t.2.1 0, L.getD t.2.2.1 0, L.getD t.2.2.2 0]

def tetVolL (L : List Q3) (t : ℕ × ℕ × ℕ × ℕ) : ℚ :=
  tetVolQ (L.getD t.1 0) (L.getD t.2.1 0) (L.getD t.2.2.1 0) (L.getD t.2.2.2 0)

/-- the sum of the volumes of all the tetrahedra of all the copies -/
def volQ : ℚ := ((List.finRange c.mots.length).map fun k =>
  ((List.finRange c.tets.length).map fun p => tetVolL (c.copyL k) c.tets[p]).sum).sum

def check : Bool :=
  decide (0 < c.D) && c.normals.all nz && c.mots.all (Mot.gortho c.hex) &&
  ((List.finRange c.mots.length).all fun k => (c.copyL k).all fun z => inR c.par (c.crd z) c.D) &&
  ((List.finRange c.mots.length).all fun i => (List.finRange c.mots.length).all fun j =>
    i == j || sepAny c.normals (c.copyL i) (c.copyL j)) &&
  c.tets.all (fun t => decide (t.1 < c.corners.length) && decide (t.2.1 < c.corners.length) &&
    decide (t.2.2.1 < c.corners.length) && decide (t.2.2.2 < c.corners.length)) &&
  ((List.finRange c.mots.length).all fun k => (List.finRange c.tets.length).all fun p =>
    (List.finRange c.tets.length).all fun q =>
      p == q || sepAny c.normals (tetPts (c.copyL k) c.tets[p]) (tetPts (c.copyL k) c.tets[q])) &&
  decide (c.volQ = if c.par then c.D else c.D / 2)

section parts

variable {c}

theorem D_pos (h : c.check = true) : 0 < c.D := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.1.1.1

theorem normals_ok (h : c.check = true) : c.normals.all nz = true := by
  simp only [check, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.2

theorem gortho_ok (h : c.check = true) (k : Fin c.mots.length) : c.mots[k].gortho c.hex = true := by
  simp only [check, Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.1.1.1.1.1.2 _ (List.getElem_mem _)

theorem inside_ok (h : c.check = true) (k : Fin c.mots.length) : ∀ z ∈ c.copyL k, inR c.par (c.crd z) c.D = true := by
  simp only [check, Bool.and_eq_true] at h
  exact List.all_eq_true.mp (List.all_eq_true.mp h.1.1.1.1.2 k (List.mem_finRange k))

theorem sep_ok (h : c.check = true) {i j : Fin c.mots.length} (hij : i ≠ j) :
    sepAny c.normals (c.copyL i) (c.copyL j) = true := by
  simp only [check, Bool.and_eq_true] at h
  have := List.all_eq_true.mp (List.all_eq_true.mp h.1.1.1.2 i (List.mem_finRange i)) j (List.mem_finRange j)
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  exact this.resolve_left hij

theorem idx_ok (h : c.check = true) : ∀ t ∈ c.tets, t.1 < c.corners.length ∧ t.2.1 < c.corners.length ∧
    t.2.2.1 < c.corners.length ∧ t.2.2.2 < c.corners.length := by
  simp only [check, Bool.and_eq_true] at h
  intro t ht
  have := List.all_eq_true.mp h.1.1.2 t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem tetsep_ok (h : c.check = true) (k : Fin c.mots.length) {p q : Fin c.tets.length} (hpq : p ≠ q) :
    sepAny c.normals (tetPts (c.copyL k) c.tets[p]) (tetPts (c.copyL k) c.tets[q]) = true := by
  simp only [check, Bool.and_eq_true] at h
  have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h.1.2 k (List.mem_finRange k)) p
    (List.mem_finRange p)) q (List.mem_finRange q)
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  exact this.resolve_left hpq

theorem vol_ok (h : c.check = true) : c.volQ = if c.par then c.D else c.D / 2 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2

end parts

/-! ### The region in the frame -/

/-- the real coordinate `r` of a point of space, times `D` -/
noncomputable def crdR (r : Fin 3) (z : Space) : ℝ := lin (c.dual r) z - (dotQ (c.dual r) c.o : ℝ)

theorem crdR_toSp (r : Fin 3) (v : Q3) : c.crdR r (toSp v) = (c.crd v r : ℝ) := by
  rw [crdR, lin_toSp, crd]; push_cast; ring

theorem continuous_crdR (r : Fin 3) : Continuous (c.crdR r) := by
  have : c.crdR r = fun z => inner ℝ (toSp (c.dual r)) z - (dotQ (c.dual r) c.o : ℝ) := by
    funext z; rw [crdR, lin_eq_inner]
  rw [this]; fun_prop

theorem crdR_comb (x y : Space) (a b : ℝ) (hab : a + b = 1) (r : Fin 3) :
    c.crdR r (a • x + b • y) = a * c.crdR r x + b * c.crdR r y := by
  simp only [crdR, lin, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (dotQ (c.dual r) c.o : ℝ) * hab

/-- the region on real coordinates -/
def inRR (p : Bool) (a : Fin 3 → ℝ) (K : ℝ) : Prop :=
  0 ≤ a 0 ∧ 0 ≤ a 1 ∧ 0 ≤ a 2 ∧ a 2 ≤ K ∧ (if p then a 0 ≤ K ∧ a 1 ≤ K else a 0 + a 1 ≤ K)

/-- the region in the frame -/
def Hs (p : Bool) : Set Space := {z | inRR p (fun r => c.crdR r z) c.D}

theorem inRR_of_inR {p : Bool} {a : Fin 3 → ℚ} {K : ℚ} (h : inR p a K = true) :
    inRR p (fun r => (a r : ℝ)) K := by
  cases p <;> simp only [inR, Bool.and_eq_true, decide_eq_true_eq, ite_true, ite_false, Bool.false_eq_true] at h <;>
    simp only [inRR, ite_true, ite_false, Bool.false_eq_true] <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    first | exact_mod_cast h.1.1.1.1 | exact_mod_cast h.1.1.1.2 | exact_mod_cast h.1.1.2 | exact_mod_cast h.1.2 |
      exact ⟨by exact_mod_cast h.2.1, by exact_mod_cast h.2.2⟩ | exact_mod_cast h.2

theorem comb_nonneg {a b X Y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : 0 ≤ X) (hY : 0 ≤ Y) : 0 ≤ a * X + b * Y := by
  positivity

theorem comb_le {a b X Y K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hX : X ≤ K) (hY : Y ≤ K) :
    a * X + b * Y ≤ K := by
  have e : a * K + b * K = K := by rw [← add_mul, hab, one_mul]
  have := mul_le_mul_of_nonneg_left hX ha
  have := mul_le_mul_of_nonneg_left hY hb
  linarith

theorem convex_Hs (p : Bool) : Convex ℝ (c.Hs p) := by
  intro x hx y hy a b ha hb hab
  simp only [Hs, mem_ofPred_eq, inRR, c.crdR_comb x y a b hab] at hx hy ⊢
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4⟩ := hy
  refine ⟨comb_nonneg ha hb x0 y0, comb_nonneg ha hb x1 y1, comb_nonneg ha hb x2 y2, comb_le ha hb hab x3 y3, ?_⟩
  cases p
  · simp only [Bool.false_eq_true, ite_false] at x4 y4 ⊢
    have := comb_le ha hb hab x4 y4; linarith
  · simp only [ite_true] at x4 y4 ⊢
    exact ⟨comb_le ha hb hab x4.1 y4.1, comb_le ha hb hab x4.2 y4.2⟩

theorem isClosed_Hs (p : Bool) : IsClosed (c.Hs p) := by
  have h0 := c.continuous_crdR 0
  have h1 := c.continuous_crdR 1
  have h2 := c.continuous_crdR 2
  cases p
  · simp only [Hs, inRR, Bool.false_eq_true, ite_false, ofPred_and]
    exact (isClosed_le continuous_const h0).inter ((isClosed_le continuous_const h1).inter
      ((isClosed_le continuous_const h2).inter ((isClosed_le h2 continuous_const).inter
      (isClosed_le (h0.add h1) continuous_const))))
  · simp only [Hs, inRR, ite_true, ofPred_and]
    exact (isClosed_le continuous_const h0).inter ((isClosed_le continuous_const h1).inter
      ((isClosed_le continuous_const h2).inter ((isClosed_le h2 continuous_const).inter
      ((isClosed_le h0 continuous_const).inter (isClosed_le h1 continuous_const)))))

/-- the dual vectors pick out the coordinates along the edges -/
theorem crdR_comb_edges (g : Fin 3 → ℝ) (r : Fin 3) :
    c.crdR r (toSp c.o + ∑ i, g i • toSp (c.b i)) = g r * c.D := by
  fin_cases r <;>
  · simp only [crdR, lin, dual, crossQ, D, det3Q, dotQ, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply,
      toSp_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
    simp
    ring

/-- every point is `o` plus its coordinates along the edges (Cramer) -/
theorem eq_comb (h : c.D ≠ 0) (z : Space) : z = toSp c.o + ∑ i, (c.crdR i z / c.D) • toSp (c.b i) := by
  have hD : (c.D : ℝ) ≠ 0 := by exact_mod_cast h
  have hDe : (c.D : ℝ) = (c.b 0 0 : ℝ) * ((c.b 1 1) * (c.b 2 2) - (c.b 1 2) * (c.b 2 1)) +
      (c.b 0 1) * ((c.b 1 2) * (c.b 2 0) - (c.b 1 0) * (c.b 2 2)) +
      (c.b 0 2) * ((c.b 1 0) * (c.b 2 1) - (c.b 1 1) * (c.b 2 0)) := by
    simp [D, det3Q, dotQ, crossQ]
  ext j
  simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three,
    toSp_apply]
  field_simp
  rw [hDe]
  fin_cases j <;>
  · simp [crdR, lin, dual, crossQ, dotQ]
    ring

theorem Hs_true (h : 0 < c.D) :
    c.Hs true = toSp c.o +ᵥ parallelepiped fun i => toSp (c.b i) := by
  have hD : (0 : ℝ) < c.D := by exact_mod_cast h
  ext z
  simp only [Hs, inRR, ite_true, mem_ofPred_eq, mem_vadd_set, mem_parallelepiped_iff, vadd_eq_add]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    refine ⟨∑ i, (c.crdR i z / c.D) • toSp (c.b i), ⟨fun i => c.crdR i z / c.D, ?_, rfl⟩, (c.eq_comb h.ne' z).symm⟩
    simp only [mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
    refine ⟨fun i => div_nonneg ?_ hD.le, fun i => (div_le_one hD).2 ?_⟩ <;> fin_cases i <;> assumption
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    simp only [mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply] at ht
    simp only [c.crdR_comb_edges]
    have l : ∀ i, 0 ≤ t i * c.D := fun i => mul_nonneg (ht.1 i) hD.le
    have u : ∀ i, t i * c.D ≤ c.D := fun i => by nlinarith [ht.2 i]
    exact ⟨l 0, l 1, l 2, u 2, u 0, u 1⟩

theorem Hs_false (h : 0 < c.D) :
    c.Hs false = triPrism (toSp c.o) (toSp (c.b 0)) (toSp (c.b 1)) (toSp (c.b 2)) := by
  have hD : (0 : ℝ) < c.D := by exact_mod_cast h
  have key : ∀ a b d : ℝ, toSp c.o + a • toSp (c.b 0) + b • toSp (c.b 1) + d • toSp (c.b 2) =
      toSp c.o + ∑ i, (![a, b, d] i) • toSp (c.b i) := by
    intro a b d; simp [Fin.sum_univ_three, add_assoc]
  ext z
  simp only [Hs, inRR, Bool.false_eq_true, ite_false, mem_ofPred_eq, triPrism]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨c.crdR 0 z / c.D, c.crdR 1 z / c.D, c.crdR 2 z / c.D, div_nonneg h0 hD.le, div_nonneg h1 hD.le, ?_,
      div_nonneg h2 hD.le, (div_le_one hD).2 h3, ?_⟩
    · rw [← add_div, div_le_one hD]; exact h4
    · rw [key]; exact (c.eq_comb h.ne' z).trans (by simp [Fin.sum_univ_three])
  · rintro ⟨a, b, d, ha, hb, hab, hd0, hd1, rfl⟩
    rw [key]
    simp only [c.crdR_comb_edges, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    refine ⟨mul_nonneg ha hD.le, mul_nonneg hb hD.le, mul_nonneg hd0 hD.le, by nlinarith, by nlinarith⟩

theorem Hs_true' (h : 0 < c.D) :
    c.Hs true = parReg (toSp c.o) (toSp (c.b 0)) (toSp (c.b 1)) (toSp (c.b 2)) := by
  have hD : (0 : ℝ) < c.D := by exact_mod_cast h
  have key : ∀ a b d : ℝ, toSp c.o + a • toSp (c.b 0) + b • toSp (c.b 1) + d • toSp (c.b 2) =
      toSp c.o + ∑ i, (![a, b, d] i) • toSp (c.b i) := by
    intro a b d; simp [Fin.sum_univ_three, add_assoc]
  ext z
  simp only [Hs, inRR, ite_true, mem_ofPred_eq, parReg]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    refine ⟨c.crdR 0 z / c.D, c.crdR 1 z / c.D, c.crdR 2 z / c.D, div_nonneg h0 hD.le, (div_le_one hD).2 h4,
      div_nonneg h1 hD.le, (div_le_one hD).2 h5, div_nonneg h2 hD.le, (div_le_one hD).2 h3, ?_⟩
    rw [key]; exact (c.eq_comb h.ne' z).trans (by simp [Fin.sum_univ_three])
  · rintro ⟨a, b, d, ha0, ha1, hb0, hb1, hd0, hd1, rfl⟩
    rw [key]
    simp only [c.crdR_comb_edges, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    refine ⟨mul_nonneg ha0 hD.le, mul_nonneg hb0 hD.le, mul_nonneg hd0 hD.le, by nlinarith, by nlinarith,
      by nlinarith⟩

/-! ### Volumes -/

theorem volume_Hs_true (h : 0 < c.D) : volume (c.Hs true) = ENNReal.ofReal c.D := by
  rw [c.Hs_true h, Cert.volume_vadd_parallelepiped]
  congr 1
  rw [Matrix.det_fin_three]
  have : ((Matrix.of fun i j => toSp (c.b j) i).det) = c.D := by
    rw [Matrix.det_fin_three]; simp [D, det3Q, dotQ, crossQ]; ring
  rw [← Matrix.det_fin_three, this, abs_of_pos (by exact_mod_cast h)]

/-- the point reflection through the centre of the parallelepiped -/
noncomputable def refl : Set Space := toSp (2 • c.o + c.b 0 + c.b 1 + c.b 2) +ᵥ
  (colMap !₂[-1, 0, 0] !₂[0, -1, 0] !₂[0, 0, -1] '' c.Hs false)

theorem crdR_corner (r : Fin 3) :
    c.crdR r (toSp (2 • c.o + c.b 0 + c.b 1 + c.b 2)) = c.D + (dotQ (c.dual r) c.o : ℝ) := by
  rw [crdR_toSp]
  fin_cases r <;> · simp [crd, D, det3Q, dotQ, crossQ, dual]; ring

theorem crdR_neg (r : Fin 3) (z : Space) :
    c.crdR r (colMap !₂[-1, 0, 0] !₂[0, -1, 0] !₂[0, 0, -1] z) = -c.crdR r z - 2 * (dotQ (c.dual r) c.o : ℝ) := by
  simp only [crdR, lin, colMap_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp; ring

theorem crdR_add (r : Fin 3) (x y : Space) :
    c.crdR r (x + y) = c.crdR r x + c.crdR r y + (dotQ (c.dual r) c.o : ℝ) := by
  simp only [crdR, lin, PiLp.add_apply]; ring

theorem refl_crd {z : Space} (hz : z ∈ c.refl) : ∃ y ∈ c.Hs false, ∀ r, c.crdR r z = c.D - c.crdR r y := by
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hz
  refine ⟨y, hy, fun r => ?_⟩
  simp only [vadd_eq_add]
  rw [crdR_add, crdR_corner, crdR_neg]; ring

theorem volume_refl : volume c.refl = volume (c.Hs false) := by
  rw [refl, measure_vadd, volume_colMap_image]
  have : rdet !₂[-1, 0, 0] !₂[0, -1, 0] !₂[0, 0, -1] = -1 := by simp [rdet]
  rw [this]; simp

theorem volume_Hs_false (h : 0 < c.D) : volume (c.Hs false) ≤ ENNReal.ofReal (c.D / 2) := by
  have hD : (0 : ℝ) < c.D := by exact_mod_cast h
  have sub1 : c.Hs false ⊆ c.Hs true := by
    rintro z ⟨h0, h1, h2, h3, h4⟩
    exact ⟨h0, h1, h2, h3, by simp only [ite_true]; constructor <;> simp only [Bool.false_eq_true, ite_false] at h4 <;>
      linarith⟩
  have sub2 : c.refl ⊆ c.Hs true := by
    intro z hz
    obtain ⟨y, ⟨h0, h1, h2, h3, h4⟩, e⟩ := c.refl_crd hz
    simp only [Bool.false_eq_true, ite_false] at h4
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [e, ite_true] <;> first | (constructor <;> linarith) | linarith
  have hn : toSp (c.dual 0 + c.dual 1) ≠ 0 := by
    intro h0
    have := congrArg (fun z => lin (c.b 0) z) h0
    simp only [lin_toSp] at this
    have hz : lin (c.b 0) (0 : Space) = 0 := by simp [lin]
    rw [hz] at this
    have e : dotQ (c.b 0) (c.dual 0 + c.dual 1) = c.D := by simp [D, det3Q, dotQ, crossQ, dual]; ring
    rw [e] at this; exact absurd (by exact_mod_cast this) h.ne'
  have inter : c.Hs false ∩ c.refl ⊆ plane (toSp (c.dual 0 + c.dual 1))
      (c.D + (dotQ (c.dual 0) c.o : ℝ) + (dotQ (c.dual 1) c.o : ℝ)) := by
    rintro z ⟨⟨h0, h1, h2, h3, h4⟩, hz⟩
    obtain ⟨y, ⟨g0, g1, g2, g3, g4⟩, e⟩ := c.refl_crd hz
    simp only [Bool.false_eq_true, ite_false] at h4 g4
    have e0 := e 0; have e1 := e 1
    show inner ℝ _ z = _
    rw [← lin_eq_inner]
    have : lin (c.dual 0 + c.dual 1) z = lin (c.dual 0) z + lin (c.dual 1) z := by
      simp only [lin, Pi.add_apply]; push_cast; ring
    rw [this]
    simp only [crdR] at e0 e1 h4 g4 ⊢
    linarith
  have hnull : volume (c.Hs false ∩ c.refl) = 0 := measure_mono_null inter (volume_plane hn _)
  have hu := measure_union_add_inter (μ := volume) c.refl (c.isClosed_Hs false).measurableSet
  rw [inter_comm, hnull, add_zero, volume_refl] at hu
  have h2 : volume (c.Hs false) + volume (c.Hs false) ≤ ENNReal.ofReal c.D := by
    rw [← hu, ← c.volume_Hs_true h]
    exact measure_mono (union_subset sub2 sub1)
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat,
    ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_two]
  exact h2

/-- the volume of the region is at most the sum of the tetrahedra -/
theorem volume_H_le (h : c.check = true) : volume (c.Hs c.par) ≤ ENNReal.ofReal (c.volQ : ℝ) := by
  rw [vol_ok h]
  cases hp : c.par
  · simp only [Bool.false_eq_true, ite_false]; push_cast; exact c.volume_Hs_false (D_pos h)
  · simp only [ite_true]; exact (c.volume_Hs_true (D_pos h)).le

/-! ### The copies -/

/-- copy `k` in the frame -/
def C (k : Fin c.mots.length) : Set Space := hullL (c.copyL k)

theorem C_sub (h : c.check = true) (k : Fin c.mots.length) : c.C k ⊆ c.Hs c.par := by
  apply convexHull_min _ (c.convex_Hs _)
  rintro _ ⟨v, hv, rfl⟩
  have := inRR_of_inR (inside_ok h k v hv)
  simp only [Hs, mem_ofPred_eq, crdR_toSp]
  exact this

theorem tetPts_sub (h : c.check = true) (k : Fin c.mots.length) (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ c.tets) :
    hullL (tetPts (c.copyL k) t) ⊆ c.C k := by
  apply convexHull_mono
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨i0, i1, i2, i3⟩ := idx_ok h t ht
  have hl : (c.copyL k).length = c.corners.length := List.length_map _
  refine ⟨v, ?_, rfl⟩
  simp only [tetPts, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;>
  · rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _

theorem tetVolL_nonneg (L : List Q3) (t : ℕ × ℕ × ℕ × ℕ) : 0 ≤ tetVolL L t := by
  unfold tetVolL tetVolQ; positivity

theorem volume_C_ge (h : c.check = true) (k : Fin c.mots.length) :
    ENNReal.ofReal ((((List.finRange c.tets.length).map fun p => tetVolL (c.copyL k) c.tets[p]).sum : ℚ) : ℝ) ≤
      volume (c.C k) := by
  rw [← Fin.sum_univ_def, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg (fun p _ => by
    exact_mod_cast tetVolL_nonneg _ _)]
  have hU : volume (⋃ p : Fin c.tets.length, hullL (tetPts (c.copyL k) c.tets[p])) =
      ∑ p : Fin c.tets.length, volume (hullL (tetPts (c.copyL k) c.tets[p])) := by
    rw [measure_iUnion₀, tsum_fintype]
    · intro p q hpq
      exact sepAny_sound (normals_ok h) (tetsep_ok h k hpq)
    · intro p; exact (measurableSet_hullL _).nullMeasurableSet
  refine le_trans ?_ (measure_mono (iUnion_subset fun p : Fin c.tets.length => c.tetPts_sub h k c.tets[p] (List.getElem_mem p.isLt)))
  rw [hU]
  gcongr with p
  exact volume_tetL_ge _ _ _ _

theorem union_eq (h : c.check = true) : (⋃ k, c.C k) = c.Hs c.par := by
  set H := c.Hs c.par
  set U := ⋃ k, c.C k
  have hUH : U ⊆ H := iUnion_subset (c.C_sub h)
  have hUc : IsClosed U := isClosed_iUnion_of_finite fun k => (isCompact_hullL _).isClosed
  have hvol : volume U = ∑ k, volume (c.C k) := by
    rw [measure_iUnion₀, tsum_fintype]
    · intro i j hij; exact sepAny_sound (normals_ok h) (sep_ok h hij)
    · intro k; exact (measurableSet_hullL _).nullMeasurableSet
  have hgeU : ENNReal.ofReal (c.volQ : ℝ) ≤ volume U := by
    rw [hvol, volQ, ← Fin.sum_univ_def, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg (fun k _ => by
      exact_mod_cast List.sum_nonneg (fun x hx => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx; exact tetVolL_nonneg _ _))]
    gcongr with k
    exact c.volume_C_ge h k
  have hge : volume H ≤ volume U := (c.volume_H_le h).trans hgeU
  have hfin : volume U ≠ ⊤ := by
    rw [hvol]; exact ENNReal.sum_ne_top.2 fun k _ => (isCompact_hullL _).measure_lt_top.ne
  have hdiff : volume (H \ U) = 0 := by
    rw [measure_sdiff hUH hUc.measurableSet.nullMeasurableSet hfin]
    exact tsub_eq_zero_of_le hge
  have hvq : (0 : ℝ) < c.volQ := by
    have hD := D_pos h
    rw [vol_ok h]; split_ifs <;> exact_mod_cast (by positivity)
  have hpos : 0 < volume H :=
    (ENNReal.ofReal_pos.2 hvq).trans_le (hgeU.trans (measure_mono hUH))
  have hint := Cert.interior_nonempty_of_volume_pos (c.convex_Hs _) hpos
  refine Subset.antisymm hUH fun x hx => ?_
  by_contra hxU
  have hcl : x ∈ closure (interior H) := by
    rw [(c.convex_Hs _).closure_interior_eq_closure_of_nonempty_interior hint]; exact subset_closure hx
  obtain ⟨y, hyO, hyI⟩ := mem_closure_iff.1 hcl Uᶜ hUc.isOpen_compl hxU
  have hO : IsOpen (interior H ∩ Uᶜ) := isOpen_interior.inter hUc.isOpen_compl
  have := hO.measure_pos volume (⟨y, hyI, hyO⟩ : (interior H ∩ Uᶜ).Nonempty)
  have hsub : interior H ∩ Uᶜ ⊆ H \ U := fun z hz => ⟨interior_subset hz.1, hz.2⟩
  exact (this.trans_le (measure_mono hsub)).ne' hdiff

/-! ### The filling -/

/-- **a checked region certificate gives Goldberg's count** -/
theorem filledBy (h : c.check = true) {P R : Set Space} (hP : convexHull ℝ (frameSet c.hex c.corners) = P)
    (hR : frameL c.hex '' c.Hs c.par = R) : FilledBy P c.mots.length R := by
  subst hP hR
  have hC : ∀ k, (c.mots[k]).fmotion c.hex (gortho_ok h k) '' convexHull ℝ (frameSet c.hex c.corners) =
      frameL c.hex '' c.C k := by
    intro k
    rw [image_hull, Mot.image_frameSet, C, image_hullL]; rfl
  refine ⟨fun k => (c.mots[k]).fmotion c.hex (gortho_ok h k), ?_, ?_⟩
  · simp only [hC, ← image_iUnion, c.union_eq h]
  · intro i j hij
    simp only [hC]
    have e : ∀ S : Set Space, interior (frameL c.hex '' S) = frameL c.hex '' interior S :=
      fun S => ((frameL c.hex).toHomeomorph.image_interior S).symm
    rw [e, e]
    refine (Set.disjoint_image_iff (frameL c.hex).injective).2 ?_
    rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter]
    exact interior_eq_empty_of_null (sepAny_sound (normals_ok h) (sep_ok h hij))

theorem image_parallelepiped_vadd (hex : Bool) (o : Space) (v : Fin 3 → Space) :
    frameL hex '' (o +ᵥ parallelepiped v) = frameL hex o +ᵥ parallelepiped (fun i => frameL hex (v i)) := by
  ext z
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨t, ht, rfl⟩ := (mem_parallelepiped_iff _ _).1 hy
    exact ⟨_, (mem_parallelepiped_iff _ _).2 ⟨t, ht, rfl⟩, by simp [map_sum, map_smul]⟩
  · rintro ⟨_, hy, rfl⟩
    obtain ⟨t, ht, rfl⟩ := (mem_parallelepiped_iff _ _).1 hy
    exact ⟨o + ∑ i, t i • v i, ⟨_, (mem_parallelepiped_iff _ _).2 ⟨t, ht, rfl⟩, rfl⟩, by simp [map_sum, map_smul]⟩

theorem image_triPrism (hex : Bool) (o u v w : Space) :
    frameL hex '' triPrism o u v w = triPrism (frameL hex o) (frameL hex u) (frameL hex v) (frameL hex w) := by
  ext z
  simp only [triPrism, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨a, b, d, h1, h2, h3, h4, h5, rfl⟩, rfl⟩; exact ⟨a, b, d, h1, h2, h3, h4, h5, by simp⟩
  · rintro ⟨a, b, d, h1, h2, h3, h4, h5, rfl⟩
    exact ⟨_, ⟨a, b, d, h1, h2, h3, h4, h5, rfl⟩, by simp⟩

theorem image_parReg (hex : Bool) (o u v w : Space) :
    frameL hex '' parReg o u v w = parReg (frameL hex o) (frameL hex u) (frameL hex v) (frameL hex w) := by
  ext z
  simp only [parReg, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨a, b, d, h1, h2, h3, h4, h5, h6, rfl⟩, rfl⟩; exact ⟨a, b, d, h1, h2, h3, h4, h5, h6, by simp⟩
  · rintro ⟨a, b, d, h1, h2, h3, h4, h5, h6, rfl⟩
    exact ⟨_, ⟨a, b, d, h1, h2, h3, h4, h5, h6, rfl⟩, by simp⟩

/-- the region of a parallelepiped certificate in space -/
theorem region_true (h : c.check = true) (hp : c.par = true) :
    frameL c.hex '' c.Hs c.par =
      parReg (framePt c.hex c.o) (framePt c.hex (c.b 0)) (framePt c.hex (c.b 1)) (framePt c.hex (c.b 2)) := by
  rw [hp, c.Hs_true' (D_pos h), image_parReg]
  simp only [frameL_toSp]

/-- the region of a prism certificate in space -/
theorem region_false (h : c.check = true) (hp : c.par = false) :
    frameL c.hex '' c.Hs c.par =
      triPrism (framePt c.hex c.o) (framePt c.hex (c.b 0)) (framePt c.hex (c.b 1)) (framePt c.hex (c.b 2)) := by
  rw [hp, c.Hs_false (D_pos h), image_triPrism]
  simp only [frameL_toSp]

end RCert

end GoldbergRevisited
