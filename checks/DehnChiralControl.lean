module

public import GoldbergRevisited.DehnPentaControls
public import GoldbergRevisited.ChiralMultiControls
public import GoldbergRevisited.ChiralPrismControls
/-! Failing controls for the Dehn invariants and the chirality of every member: wrong claims, each "proved" the way
the true statements are proved. Every `example` below must be REJECTED (sixteen examples, each with an error).
Run: `lake env lean checks/DehnChiralControl.lean`. -/
open GoldbergRevisited DehnCanon.Library Multi

-- 5-IX outside its range
example : dehnSet (goldberg5IX 3) = 0 := goldberg5IX_dehnSet 3 (by norm_num) (by norm_num)
-- 5-VIII-1 with the width changed below 3 h c
example : dehnSet (goldberg5VIII1 1 (1 / 2) 1) = 0 := goldberg5VIII1_dehnSet 1 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
-- 5-XII at a = 0 (a right prism) is outside the chirality theorem
example : ¬ Achiral (goldberg5XII 0 1) := goldberg5XII_chiral 0 1 (by norm_num) (by norm_num)
-- 5-VIII-1 with the width below 3 h c
example : ¬ Achiral (goldberg5VIII1 1 (1 / 2) 1) := goldberg5VIII1_chiral 1 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
-- the achiral member of 5-XIII-0 is excluded
example : ¬ Achiral (goldberg5XIII0 (√2 / 4) (3 * √2 / 4)) :=
  goldberg5XIII0_chiral _ _ (by positivity) (by positivity) (by simp)
-- the right prism of 5-XIII-1 is excluded
example : ¬ Achiral (goldberg5XIII1 0 2 1) := goldberg5XIII1_chiral 0 2 1 le_rfl (by norm_num) (by norm_num) (by norm_num)
-- the sign test on a box with a zero, claimed true
example : nzB ![.gt 0, .gt 0, .pt 0] [[[], [-1]], [[1]]] = true := by decide +kernel
-- the search of 5-XIV-1 without its combination, claimed true
example : chkT gH cpM5XIV1 wM5XIV1 bxM5XIV1 (.leaf []) = true := by decide +kernel
-- 5-XII on a box that contains the right prisms, claimed true
example : chkT gH cpM5XII wM5XII ![.pt 0, .gt 0, .pt 0] (.leaf []) = true := by decide +kernel
-- a right prism is not covered by the chirality theorem of 5-I
example : ¬ Achiral (goldberg5I 4 1 3 0 0 3) :=
  goldberg5I_chiral _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
-- an isosceles oblique prism with the lateral edge in the mirror plane is not covered
example : ¬ Achiral (goldberg5I 5 3 4 1 (1 / 2) 1) :=
  goldberg5I_chiral _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
-- the representative is not achiral
example : Achiral (goldberg5I 4 1 3 1 1 3) :=
  (goldberg5I_achiral_iff _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
-- the twelve maps without injectivity, claimed
example : ∀ p0 p1 p3 p4 : Fin 6, (∀ k, uz p4 k + uz p0 k = uz p1 k + uz p3 k) → p0 ≠ p1 := by decide +kernel
-- the achiral member of 5-XIII-0 as the end k = 0 of 5-XIII-1
example : ¬ Achiral (goldberg5XIII1 (√2 / 4) (3 * √2 / 4) 0) :=
  goldberg5XIII1_chiral_closed _ _ _ (by positivity) (by positivity) le_rfl (by positivity) (by simp) (by simp)
-- the achiral member of 5-XIV-0 as the end f = 0 of 5-XIV-1
example : ¬ Achiral (goldberg5XIV1 (√2 / 4) (√2 / 4) 0) :=
  goldberg5XIV1_chiral_closed _ _ _ (by positivity) (by positivity) (by positivity) le_rfl (by simp)
-- the end k = 0 on the whole line h = 3a, claimed to pass
example : chkT5 gL cpM5XIII0L wM5XIII0L bxM5XIII1khL (.leaf []) = true := by decide +kernel
