module

public import GoldbergRevisited.DehnPenta
public import DehnCanon.Dehn4Similar

@[expose] public section

/-!
# Controls for the Dehn invariant theorems

* The Dehn invariant used is not trivial: the regular tetrahedron has a non-zero invariant (DehnCanon library), so
  by `dehnSet_eq_zero_of_isTiling` it has no lattice-periodic tiling of space by congruent copies.
* Outside the stated ranges the hypotheses of the theorems fail.
-/

namespace GoldbergRevisited

open DehnCanon.Library (dehnSet IsPoly tetraSet dehnSet_tetra_ne_zero)

/-- **control (the theorem has content)**: the regular tetrahedron, whose Dehn invariant is not zero, has no
lattice-periodic tiling by finitely many classes of congruent copies -/
theorem tetra_no_periodic_tiling (f : Frame) {m : ℕ}
    (G : Fin m × (Fin 3 → ℤ) → Space ≃ᵃⁱ[ℝ] Space) (hG : ∀ k x z, G (k, x) z = f.lat x + G (k, 0) z) :
    ¬ IsTiling (tetraSet : Set Space) G :=
  fun ht => dehnSet_tetra_ne_zero (dehnSet_eq_zero_of_isTiling f DehnCanon.Library.isPoly_tetra G hG ht)

/-- **control (range)**: the end conditions of 5-IX (`0 ≤ a ≤ 2`) fail at `a = 3`, and those of 5-VIII-1
(`3 h c < W`) fail at the changed width `W = 1` of the representative `h = 1, c = 1/2` -/
theorem control_ranges : ¬ ((3 : ℝ) ≤ 2) ∧ ¬ (3 * ((1 : ℝ) * (1 / 2)) < 1) := by
  constructor <;> norm_num

end GoldbergRevisited
