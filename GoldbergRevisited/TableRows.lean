module

public import GoldbergRevisited.TableBasic

@[expose] public section

/-!
# Goldberg's Table II, cell by cell

For each of the nineteen rows (`goldbergTable`, in `Statement`) at Goldberg's own construction:

* `rowX_lE`, `rowX_aE`: the length of edge `E` as `q √m` and its dihedral angle as `arccos (n / √d)`, rational
  `q, m, n, d` decided in the kernel;
* `rowX_fE`: the relation of the angle at `E` to an earlier one (equal, supplementary, complementary, double,
  or a rational multiple of `π`);
* `rowX_cLE`, `rowX_cAE` (a printed cell that holds) and `rowX_nLE`, `rowX_nAE` (a printed cell that fails);
* `rowX_cells`: every printed cell holds exactly when it is not listed in `goldbergDisagreements`;
* `rowX_sum`, `rowX_psum`, `rowX_rowsum`: the sum of the dihedral angles, against the printed sum and against the
  sum of the printed cells;
* `rowX_link`, `rowX_edges`: the corners of the row span the piece of the paper, and every column is a true edge of
  it with the two facets named in the row.
-/

namespace GoldbergRevisited

open Set Real

-- the proofs below are generated from one template per kind of cell; some steps close early on some rows
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

namespace Row

variable (r : Row)

/-- the lateral dihedral angles of a row whose corners `0, 1, 2, 3, 4, 5` form a triangular prism add up to `π` -/
theorem prism (hE : r.cq 4 - r.cq 1 = r.cq 3 - r.cq 0) (hF : r.cq 5 - r.cq 2 = r.cq 3 - r.cq 0)
    (hB : cosNQ r.hex (r.cq 3 - r.cq 0) (r.cq 1 - r.cq 0) (r.cq 1 - r.cq 0) ≠ 0) :
    dihedral (r.pt 0) (r.pt 3) (r.pt 1) (r.pt 2) + dihedral (r.pt 1) (r.pt 4) (r.pt 0) (r.pt 2) +
      dihedral (r.pt 2) (r.pt 5) (r.pt 0) (r.pt 1) = π := by
  apply dihedral_prism
  · simp only [pt_eq, ← framePt_sub, hE]
  · simp only [pt_eq, ← framePt_sub, hF]
  · intro h0
    have h1 := inner_perpTo (r.pt 3 - r.pt 0) (r.pt 1 - r.pt 0) (r.pt 1 - r.pt 0)
    rw [h0, inner_zero_left] at h1
    simp only [pt_eq, ← framePt_sub, inner_framePt] at h1
    apply hB
    have : ((cosNQ r.hex (r.cq 3 - r.cq 0) (r.cq 1 - r.cq 0) (r.cq 1 - r.cq 0) : ℚ) : ℝ) = 0 := by
      unfold cosNQ; push_cast; linarith
    exact_mod_cast this

end Row

theorem row5I_prism : row5I.ang 6 + row5I.ang 7 + row5I.ang 8 = π := by
  have := row5I.prism (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [← this, add_assoc, add_assoc]
  rfl

/-! ### 5-I -/


theorem row5I_l0 : row5I.len 0 = ((4 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5I.len_nf 0 4 1 (by decide +kernel)

theorem row5I_l1 : row5I.len 1 = ((3 : ℚ) : ℝ) * √((2 : ℚ) : ℝ) := row5I.len_nf 1 3 2 (by decide +kernel)

theorem row5I_l2 : row5I.len 2 = ((1 : ℚ) : ℝ) * √((10 : ℚ) : ℝ) := row5I.len_nf 2 1 10 (by decide +kernel)

theorem row5I_l3 : row5I.len 3 = ((4 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5I.len_nf 3 4 1 (by decide +kernel)

theorem row5I_l4 : row5I.len 4 = ((3 : ℚ) : ℝ) * √((2 : ℚ) : ℝ) := row5I.len_nf 4 3 2 (by decide +kernel)

theorem row5I_l5 : row5I.len 5 = ((1 : ℚ) : ℝ) * √((10 : ℚ) : ℝ) := row5I.len_nf 5 1 10 (by decide +kernel)

theorem row5I_l6 : row5I.len 6 = ((1 : ℚ) : ℝ) * √((11 : ℚ) : ℝ) := row5I.len_nf 6 1 11 (by decide +kernel)

theorem row5I_l7 : row5I.len 7 = ((1 : ℚ) : ℝ) * √((11 : ℚ) : ℝ) := row5I.len_nf 7 1 11 (by decide +kernel)

theorem row5I_l8 : row5I.len 8 = ((1 : ℚ) : ℝ) * √((11 : ℚ) : ℝ) := row5I.len_nf 8 1 11 (by decide +kernel)

theorem row5I_a0 : row5I.ang 0 = arccos (((3 : ℚ) : ℝ) / √((90 : ℚ) : ℝ)) :=
  row5I.ang_nf 0 3 90 (by decide +kernel)

theorem row5I_a1 : row5I.ang 1 = arccos (((-4 : ℚ) : ℝ) / √((88 : ℚ) : ℝ)) :=
  row5I.ang_nf 1 (-4) 88 (by decide +kernel)

theorem row5I_a2 : row5I.ang 2 = arccos (((12 / 5 : ℚ) : ℝ) / √((3384 / 25 : ℚ) : ℝ)) :=
  row5I.ang_nf 2 (12 / 5) (3384 / 25) (by decide +kernel)

theorem row5I_a3 : row5I.ang 3 = arccos (((-3 : ℚ) : ℝ) / √((90 : ℚ) : ℝ)) :=
  row5I.ang_nf 3 (-3) 90 (by decide +kernel)

theorem row5I_a4 : row5I.ang 4 = arccos (((4 : ℚ) : ℝ) / √((88 : ℚ) : ℝ)) :=
  row5I.ang_nf 4 4 88 (by decide +kernel)

theorem row5I_a5 : row5I.ang 5 = arccos (((-12 / 5 : ℚ) : ℝ) / √((3384 / 25 : ℚ) : ℝ)) :=
  row5I.ang_nf 5 (-12 / 5) (3384 / 25) (by decide +kernel)

theorem row5I_a6 : row5I.ang 6 = arccos (((28 / 11 : ℚ) : ℝ) / √((15040 / 121 : ℚ) : ℝ)) :=
  row5I.ang_nf 6 (28 / 11) (15040 / 121) (by decide +kernel)

theorem row5I_a7 : row5I.ang 7 = arccos (((12 : ℚ) : ℝ) / √((2880 / 11 : ℚ) : ℝ)) :=
  row5I.ang_nf 7 12 (2880 / 11) (by decide +kernel)

theorem row5I_a8 : row5I.ang 8 = arccos (((6 : ℚ) : ℝ) / √((1692 / 11 : ℚ) : ℝ)) :=
  row5I.ang_nf 8 6 (1692 / 11) (by decide +kernel)

theorem row5I_f3 : row5I.ang 3 = π - row5I.ang 0 := by
  rw [row5I_a3, row5I_a0] <;> exact arccos_supp_of (by decide +kernel)

theorem row5I_f4 : row5I.ang 4 = π - row5I.ang 1 := by
  rw [row5I_a4, row5I_a1] <;> exact arccos_supp_of (by decide +kernel)

theorem row5I_f5 : row5I.ang 5 = π - row5I.ang 2 := by
  rw [row5I_a5, row5I_a2] <;> exact arccos_supp_of (by decide +kernel)

theorem row5I_f8 : row5I.ang 8 = π - row5I.ang 6 - row5I.ang 7 := by
  linarith [row5I_prism]

theorem row5I_cL0 : row5I.holds (true, 0) := by
  show row5I.len 0 = row5I.len 0
  rw [row5I_l0] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5I_cL1 : row5I.holds (true, 1) := by
  show row5I.len 1 = row5I.len 1
  rw [row5I_l1] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5I_cL2 : row5I.holds (true, 2) := by
  show row5I.len 2 = row5I.len 2
  rw [row5I_l2] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5I_cL3 : row5I.holds (true, 3) := by
  show row5I.len 3 = row5I.len 0
  rw [row5I_l0, row5I_l3] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5I_cL4 : row5I.holds (true, 4) := by
  show row5I.len 4 = row5I.len 1
  rw [row5I_l1, row5I_l4] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5I_cL5 : row5I.holds (true, 5) := by
  show row5I.len 5 = row5I.len 2
  rw [row5I_l2, row5I_l5] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5I_cL6 : row5I.holds (true, 6) := by
  show row5I.len 6 = row5I.len 6
  rw [row5I_l6] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5I_cL7 : row5I.holds (true, 7) := by
  show row5I.len 7 = row5I.len 6
  rw [row5I_l6, row5I_l7] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5I_cL8 : row5I.holds (true, 8) := by
  show row5I.len 8 = row5I.len 6
  rw [row5I_l6, row5I_l8] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5I_cA0 : row5I.holds (false, 0) := by
  show row5I.ang 0 = row5I.ang 0
  (try push_cast)
  linarith [row5I_f3, row5I_f4, row5I_f5, row5I_f8]

theorem row5I_cA1 : row5I.holds (false, 1) := by
  show row5I.ang 1 = row5I.ang 1
  (try push_cast)
  linarith [row5I_f3, row5I_f4, row5I_f5, row5I_f8]

theorem row5I_nA2 : ¬ row5I.holds (false, 2) := by
  show row5I.ang 2 ≠ row5I.ang 0
  intro h
  push_cast at h
  have hn : row5I.ang 0 ≠ row5I.ang 2 := by rw [row5I_a0, row5I_a2] <;> exact arccos_ne_of (by decide +kernel)
  exact hn (by linarith [row5I_f3, row5I_f4, row5I_f5, row5I_f8, h])

theorem row5I_cA3 : row5I.holds (false, 3) := by
  show row5I.ang 3 = (((1 : ℚ) : ℝ) * π - row5I.ang 0)
  (try push_cast)
  linarith [row5I_f3, row5I_f4, row5I_f5, row5I_f8]

theorem row5I_cA4 : row5I.holds (false, 4) := by
  show row5I.ang 4 = (((1 : ℚ) : ℝ) * π - row5I.ang 1)
  (try push_cast)
  linarith [row5I_f3, row5I_f4, row5I_f5, row5I_f8]

theorem row5I_cA5 : row5I.holds (false, 5) := by
  show row5I.ang 5 = (((1 : ℚ) : ℝ) * π - (((1 : ℚ) : ℝ) * π - row5I.ang 5))
  (try push_cast)
  linarith [row5I_f3, row5I_f4, row5I_f5, row5I_f8]

theorem row5I_cA6 : row5I.holds (false, 6) := by
  show row5I.ang 6 = row5I.ang 6
  (try push_cast)
  linarith [row5I_f3, row5I_f4, row5I_f5, row5I_f8]

theorem row5I_cA7 : row5I.holds (false, 7) := by
  show row5I.ang 7 = row5I.ang 7
  (try push_cast)
  linarith [row5I_f3, row5I_f4, row5I_f5, row5I_f8]

theorem row5I_cA8 : row5I.holds (false, 8) := by
  show row5I.ang 8 = ((((1 : ℚ) : ℝ) * π - row5I.ang 6) - row5I.ang 7)
  (try push_cast)
  linarith [row5I_f3, row5I_f4, row5I_f5, row5I_f8]

theorem row5I_cells : ∀ c ∈ row5I.cells, (row5I.holds c ↔ (row5I.sym, c) ∉ goldbergDisagreements) := by
  intro c hc
  rw [show row5I.cells = [(true, 0), (true, 1), (true, 2), (true, 3), (true, 4), (true, 5), (true, 6), (true, 7), (true, 8), (false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 5), (false, 6), (false, 7), (false, 8)] by decide] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true row5I_cL0 (by decide)
  · exact iff_of_true row5I_cL1 (by decide)
  · exact iff_of_true row5I_cL2 (by decide)
  · exact iff_of_true row5I_cL3 (by decide)
  · exact iff_of_true row5I_cL4 (by decide)
  · exact iff_of_true row5I_cL5 (by decide)
  · exact iff_of_true row5I_cL6 (by decide)
  · exact iff_of_true row5I_cL7 (by decide)
  · exact iff_of_true row5I_cL8 (by decide)
  · exact iff_of_true row5I_cA0 (by decide)
  · exact iff_of_true row5I_cA1 (by decide)
  · exact iff_of_false row5I_nA2 (by decide)
  · exact iff_of_true row5I_cA3 (by decide)
  · exact iff_of_true row5I_cA4 (by decide)
  · exact iff_of_true row5I_cA5 (by decide)
  · exact iff_of_true row5I_cA6 (by decide)
  · exact iff_of_true row5I_cA7 (by decide)
  · exact iff_of_true row5I_cA8 (by decide)

theorem row5I_sum : row5I.angleSum = row5I.trueSum.eval row5I.adefs row5I.ang := by
  show row5I.ang 0 + (row5I.ang 1 + (row5I.ang 2 + (row5I.ang 3 + (row5I.ang 4 + (row5I.ang 5 + (row5I.ang 6 + (row5I.ang 7 + (row5I.ang 8 + (0))))))))) = ((4 : ℚ) : ℝ) * π
  push_cast
  linarith [row5I_f3, row5I_f4, row5I_f5, row5I_f8]

theorem row5I_psum : (row5I.angleSum = row5I.printedSum.eval row5I.adefs row5I.ang ↔ row5I.sym ≠ "5-VIII-0") := by
  refine iff_of_true ?_ (by decide)
  show row5I.ang 0 + (row5I.ang 1 + (row5I.ang 2 + (row5I.ang 3 + (row5I.ang 4 + (row5I.ang 5 + (row5I.ang 6 + (row5I.ang 7 + (row5I.ang 8 + (0))))))))) = ((4 : ℚ) : ℝ) * π
  push_cast
  linarith [row5I_f3, row5I_f4, row5I_f5, row5I_f8]

theorem row5I_rowsum : (row5I.rowSum = row5I.printedSum.eval row5I.adefs row5I.ang ↔ row5I.sym ∉ ["5-I", "5-VIII-0"]) := by
  refine iff_of_false ?_ (by decide)
  show row5I.ang 0 + (row5I.ang 1 + (row5I.ang 0 + ((((1 : ℚ) : ℝ) * π - row5I.ang 0) + ((((1 : ℚ) : ℝ) * π - row5I.ang 1) + ((((1 : ℚ) : ℝ) * π - (((1 : ℚ) : ℝ) * π - row5I.ang 5)) + (row5I.ang 6 + (row5I.ang 7 + (((((1 : ℚ) : ℝ) * π - row5I.ang 6) - row5I.ang 7) + (0))))))))) ≠ ((4 : ℚ) : ℝ) * π
  intro h
  push_cast at h
  have hn : row5I.ang 0 ≠ row5I.ang 2 := by rw [row5I_a0, row5I_a2] <;> exact arccos_ne_of (by decide +kernel)
  exact hn (by linarith [row5I_f3, row5I_f4, row5I_f5, row5I_f8, h])

theorem row5I_link : convexHull ℝ row5I.cornerSet = row5I.piece := by
  have h0 : framePt false ![0, 0, 0] = !₂[0, 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h1 : framePt false ![4, 0, 0] = !₂[(4), 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h2 : framePt false ![1, 3, 0] = !₂[(1), (3), 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h3 : framePt false ![1, 1, 3] = !₂[(1), (1), (3)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h4 : framePt false ![5, 1, 3] = !₂[(4) + (1), (1), (3)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h5 : framePt false ![2, 4, 3] = !₂[(1) + (1), (3) + (1), (3)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  show convexHull ℝ {z | ∃ v ∈ [![0, 0, 0], ![4, 0, 0], ![1, 3, 0], ![1, 1, 3], ![5, 1, 3], ![2, 4, 3]], z = framePt false v} = goldberg5I 4 1 3 1 1 3
  unfold goldberg5I
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, h0, h1, h2, h3, h4, h5]
  all_goals tauto

theorem row5I_edges : ∀ e < row5I.angs.length, row5I.isEdge e = true → IsEdgeOf (convexHull ℝ row5I.cornerSet)
    (row5I.pt (row5I.edge e).1) (row5I.pt (row5I.edge e).2.1) (row5I.pt (row5I.edge e).2.2.1) (row5I.pt (row5I.edge e).2.2.2) := by
  intro e hlt he
  have hl : row5I.angs.length = 9 := rfl
  rw [hl] at hlt
  interval_cases e
  · exact row5I.isEdgeOf_of 0 (by decide +kernel)
  · exact row5I.isEdgeOf_of 1 (by decide +kernel)
  · exact row5I.isEdgeOf_of 2 (by decide +kernel)
  · exact row5I.isEdgeOf_of 3 (by decide +kernel)
  · exact row5I.isEdgeOf_of 4 (by decide +kernel)
  · exact row5I.isEdgeOf_of 5 (by decide +kernel)
  · exact row5I.isEdgeOf_of 6 (by decide +kernel)
  · exact row5I.isEdgeOf_of 7 (by decide +kernel)
  · exact row5I.isEdgeOf_of 8 (by decide +kernel)

/-! ### 5-II-1 -/


theorem row5II1_l0 : row5II1.len 0 = ((1 / 2 : ℚ) : ℝ) * √((21 : ℚ) : ℝ) := row5II1.len_nf 0 (1 / 2) 21 (by decide +kernel)

theorem row5II1_l1 : row5II1.len 1 = ((1 / 2 : ℚ) : ℝ) * √((21 : ℚ) : ℝ) := row5II1.len_nf 1 (1 / 2) 21 (by decide +kernel)

theorem row5II1_l2 : row5II1.len 2 = ((1 : ℚ) : ℝ) * √((17 : ℚ) : ℝ) := row5II1.len_nf 2 1 17 (by decide +kernel)

theorem row5II1_l3 : row5II1.len 3 = ((1 / 2 : ℚ) : ℝ) * √((21 : ℚ) : ℝ) := row5II1.len_nf 3 (1 / 2) 21 (by decide +kernel)

theorem row5II1_l4 : row5II1.len 4 = ((1 / 2 : ℚ) : ℝ) * √((21 : ℚ) : ℝ) := row5II1.len_nf 4 (1 / 2) 21 (by decide +kernel)

theorem row5II1_l5 : row5II1.len 5 = ((1 : ℚ) : ℝ) * √((17 : ℚ) : ℝ) := row5II1.len_nf 5 1 17 (by decide +kernel)

theorem row5II1_l6 : row5II1.len 6 = ((4 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5II1.len_nf 6 4 1 (by decide +kernel)

theorem row5II1_l7 : row5II1.len 7 = ((3 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5II1.len_nf 7 3 1 (by decide +kernel)

theorem row5II1_l8 : row5II1.len 8 = ((2 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5II1.len_nf 8 2 1 (by decide +kernel)

theorem row5II1_a0 : row5II1.ang 0 = arccos (((16 / 21 : ℚ) : ℝ) / √((21760 / 441 : ℚ) : ℝ)) :=
  row5II1.ang_nf 0 (16 / 21) (21760 / 441) (by decide +kernel)

theorem row5II1_a1 : row5II1.ang 1 = arccos (((-4 / 7 : ℚ) : ℝ) / √((1360 / 49 : ℚ) : ℝ)) :=
  row5II1.ang_nf 1 (-4 / 7) (1360 / 49) (by decide +kernel)

theorem row5II1_a2 : row5II1.ang 2 = arccos (((0 : ℚ) : ℝ) / √((256 / 17 : ℚ) : ℝ)) :=
  row5II1.ang_nf 2 0 (256 / 17) (by decide +kernel)

theorem row5II1_a3 : row5II1.ang 3 = arccos (((16 / 21 : ℚ) : ℝ) / √((21760 / 441 : ℚ) : ℝ)) :=
  row5II1.ang_nf 3 (16 / 21) (21760 / 441) (by decide +kernel)

theorem row5II1_a4 : row5II1.ang 4 = arccos (((-4 / 7 : ℚ) : ℝ) / √((1360 / 49 : ℚ) : ℝ)) :=
  row5II1.ang_nf 4 (-4 / 7) (1360 / 49) (by decide +kernel)

theorem row5II1_a5 : row5II1.ang 5 = arccos (((0 : ℚ) : ℝ) / √((256 / 17 : ℚ) : ℝ)) :=
  row5II1.ang_nf 5 0 (256 / 17) (by decide +kernel)

theorem row5II1_a6 : row5II1.ang 6 = arccos (((8 : ℚ) : ℝ) / √((80 : ℚ) : ℝ)) :=
  row5II1.ang_nf 6 8 80 (by decide +kernel)

theorem row5II1_a7 : row5II1.ang 7 = arccos (((-3 : ℚ) : ℝ) / √((25 : ℚ) : ℝ)) :=
  row5II1.ang_nf 7 (-3) 25 (by decide +kernel)

theorem row5II1_a8 : row5II1.ang 8 = arccos (((8 : ℚ) : ℝ) / √((80 : ℚ) : ℝ)) :=
  row5II1.ang_nf 8 8 80 (by decide +kernel)

theorem row5II1_f1 : row5II1.ang 1 = π - row5II1.ang 0 := by
  rw [row5II1_a1, row5II1_a0] <;> exact arccos_supp_of (by decide +kernel)

theorem row5II1_f2 : row5II1.ang 2 = π / 2 := by
  rw [row5II1_a2] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5II1_f3 : row5II1.ang 3 = row5II1.ang 0 := by
  rw [row5II1_a3, row5II1_a0] <;> exact arccos_eq_of (by decide +kernel)

theorem row5II1_f4 : row5II1.ang 4 = π - row5II1.ang 0 := by
  rw [row5II1_a4, row5II1_a0] <;> exact arccos_supp_of (by decide +kernel)

theorem row5II1_f5 : row5II1.ang 5 = π / 2 := by
  rw [row5II1_a5] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5II1_f7 : row5II1.ang 7 = π - 2 * row5II1.ang 6 := by
  rw [row5II1_a7, row5II1_a6] <;> exact arccos_dbl_of (by decide +kernel)

theorem row5II1_f8 : row5II1.ang 8 = row5II1.ang 6 := by
  rw [row5II1_a8, row5II1_a6] <;> exact arccos_eq_of (by decide +kernel)

theorem row5II1_cL0 : row5II1.holds (true, 0) := by
  show row5II1.len 0 = row5II1.len 0
  rw [row5II1_l0] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5II1_cL1 : row5II1.holds (true, 1) := by
  show row5II1.len 1 = row5II1.len 0
  rw [row5II1_l0, row5II1_l1] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5II1_cL2 : row5II1.holds (true, 2) := by
  show row5II1.len 2 = row5II1.len 2
  rw [row5II1_l2] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5II1_nL3 : ¬ row5II1.holds (true, 3) := by
  show row5II1.len 3 ≠ row5II1.len 2
  rw [row5II1_l2, row5II1_l3]
  push_cast
  apply ne_of_sq_ne (by positivity) (by positivity)
  norm_num [mul_pow, div_pow]

theorem row5II1_cL4 : row5II1.holds (true, 4) := by
  show row5II1.len 4 = row5II1.len 0
  rw [row5II1_l0, row5II1_l4] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5II1_nL5 : ¬ row5II1.holds (true, 5) := by
  show row5II1.len 5 ≠ row5II1.len 0
  rw [row5II1_l0, row5II1_l5]
  push_cast
  apply ne_of_sq_ne (by positivity) (by positivity)
  norm_num [mul_pow, div_pow]

theorem row5II1_cL6 : row5II1.holds (true, 6) := by
  show row5II1.len 6 = (row5II1.len 8 + (((2 : ℚ) : ℝ) * (row5II1.len 7 - row5II1.len 8)))
  rw [row5II1_l6, row5II1_l7, row5II1_l8] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5II1_cL7 : row5II1.holds (true, 7) := by
  show row5II1.len 7 = (row5II1.len 8 + (row5II1.len 7 - row5II1.len 8))
  rw [row5II1_l7, row5II1_l8] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5II1_cL8 : row5II1.holds (true, 8) := by
  show row5II1.len 8 = row5II1.len 8
  rw [row5II1_l8] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5II1_cA0 : row5II1.holds (false, 0) := by
  show row5II1.ang 0 = row5II1.ang 0
  (try push_cast)
  linarith [row5II1_f1, row5II1_f2, row5II1_f3, row5II1_f4, row5II1_f5, row5II1_f7, row5II1_f8]

theorem row5II1_cA1 : row5II1.holds (false, 1) := by
  show row5II1.ang 1 = (((1 : ℚ) : ℝ) * π - row5II1.ang 0)
  (try push_cast)
  linarith [row5II1_f1, row5II1_f2, row5II1_f3, row5II1_f4, row5II1_f5, row5II1_f7, row5II1_f8]

theorem row5II1_cA2 : row5II1.holds (false, 2) := by
  show row5II1.ang 2 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5II1_f1, row5II1_f2, row5II1_f3, row5II1_f4, row5II1_f5, row5II1_f7, row5II1_f8]

theorem row5II1_nA3 : ¬ row5II1.holds (false, 3) := by
  show row5II1.ang 3 ≠ (((1 : ℚ) : ℝ) * π - row5II1.ang 0)
  intro h
  push_cast at h
  have hn : row5II1.ang 0 ≠ π / 2 := by rw [row5II1_a0] <;> exact arccos_ne_pi_div_two_of (by decide +kernel)
  exact hn (by linarith [row5II1_f1, row5II1_f2, row5II1_f3, row5II1_f4, row5II1_f5, row5II1_f7, row5II1_f8, h])

theorem row5II1_nA4 : ¬ row5II1.holds (false, 4) := by
  show row5II1.ang 4 ≠ row5II1.ang 0
  intro h
  push_cast at h
  have hn : row5II1.ang 0 ≠ π / 2 := by rw [row5II1_a0] <;> exact arccos_ne_pi_div_two_of (by decide +kernel)
  exact hn (by linarith [row5II1_f1, row5II1_f2, row5II1_f3, row5II1_f4, row5II1_f5, row5II1_f7, row5II1_f8, h])

theorem row5II1_cA5 : row5II1.holds (false, 5) := by
  show row5II1.ang 5 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5II1_f1, row5II1_f2, row5II1_f3, row5II1_f4, row5II1_f5, row5II1_f7, row5II1_f8]

theorem row5II1_cA6 : row5II1.holds (false, 6) := by
  show row5II1.ang 6 = (((1 / 2 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) * π - row5II1.ang 7))
  (try push_cast)
  linarith [row5II1_f1, row5II1_f2, row5II1_f3, row5II1_f4, row5II1_f5, row5II1_f7, row5II1_f8]

theorem row5II1_cA7 : row5II1.holds (false, 7) := by
  show row5II1.ang 7 = (((1 : ℚ) : ℝ) * π - (((1 : ℚ) : ℝ) * π - row5II1.ang 7))
  (try push_cast)
  linarith [row5II1_f1, row5II1_f2, row5II1_f3, row5II1_f4, row5II1_f5, row5II1_f7, row5II1_f8]

theorem row5II1_cA8 : row5II1.holds (false, 8) := by
  show row5II1.ang 8 = (((1 / 2 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) * π - row5II1.ang 7))
  (try push_cast)
  linarith [row5II1_f1, row5II1_f2, row5II1_f3, row5II1_f4, row5II1_f5, row5II1_f7, row5II1_f8]

theorem row5II1_cells : ∀ c ∈ row5II1.cells, (row5II1.holds c ↔ (row5II1.sym, c) ∉ goldbergDisagreements) := by
  intro c hc
  rw [show row5II1.cells = [(true, 0), (true, 1), (true, 2), (true, 3), (true, 4), (true, 5), (true, 6), (true, 7), (true, 8), (false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 5), (false, 6), (false, 7), (false, 8)] by decide] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true row5II1_cL0 (by decide)
  · exact iff_of_true row5II1_cL1 (by decide)
  · exact iff_of_true row5II1_cL2 (by decide)
  · exact iff_of_false row5II1_nL3 (by decide)
  · exact iff_of_true row5II1_cL4 (by decide)
  · exact iff_of_false row5II1_nL5 (by decide)
  · exact iff_of_true row5II1_cL6 (by decide)
  · exact iff_of_true row5II1_cL7 (by decide)
  · exact iff_of_true row5II1_cL8 (by decide)
  · exact iff_of_true row5II1_cA0 (by decide)
  · exact iff_of_true row5II1_cA1 (by decide)
  · exact iff_of_true row5II1_cA2 (by decide)
  · exact iff_of_false row5II1_nA3 (by decide)
  · exact iff_of_false row5II1_nA4 (by decide)
  · exact iff_of_true row5II1_cA5 (by decide)
  · exact iff_of_true row5II1_cA6 (by decide)
  · exact iff_of_true row5II1_cA7 (by decide)
  · exact iff_of_true row5II1_cA8 (by decide)

theorem row5II1_sum : row5II1.angleSum = row5II1.trueSum.eval row5II1.adefs row5II1.ang := by
  show row5II1.ang 0 + (row5II1.ang 1 + (row5II1.ang 2 + (row5II1.ang 3 + (row5II1.ang 4 + (row5II1.ang 5 + (row5II1.ang 6 + (row5II1.ang 7 + (row5II1.ang 8 + (0))))))))) = ((4 : ℚ) : ℝ) * π
  push_cast
  linarith [row5II1_f1, row5II1_f2, row5II1_f3, row5II1_f4, row5II1_f5, row5II1_f7, row5II1_f8]

theorem row5II1_psum : (row5II1.angleSum = row5II1.printedSum.eval row5II1.adefs row5II1.ang ↔ row5II1.sym ≠ "5-VIII-0") := by
  refine iff_of_true ?_ (by decide)
  show row5II1.ang 0 + (row5II1.ang 1 + (row5II1.ang 2 + (row5II1.ang 3 + (row5II1.ang 4 + (row5II1.ang 5 + (row5II1.ang 6 + (row5II1.ang 7 + (row5II1.ang 8 + (0))))))))) = ((4 : ℚ) : ℝ) * π
  push_cast
  linarith [row5II1_f1, row5II1_f2, row5II1_f3, row5II1_f4, row5II1_f5, row5II1_f7, row5II1_f8]

theorem row5II1_rowsum : (row5II1.rowSum = row5II1.printedSum.eval row5II1.adefs row5II1.ang ↔ row5II1.sym ∉ ["5-I", "5-VIII-0"]) := by
  refine iff_of_true ?_ (by decide)
  show row5II1.ang 0 + ((((1 : ℚ) : ℝ) * π - row5II1.ang 0) + (((1 / 2 : ℚ) : ℝ) * π + ((((1 : ℚ) : ℝ) * π - row5II1.ang 0) + (row5II1.ang 0 + (((1 / 2 : ℚ) : ℝ) * π + ((((1 / 2 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) * π - row5II1.ang 7)) + ((((1 : ℚ) : ℝ) * π - (((1 : ℚ) : ℝ) * π - row5II1.ang 7)) + ((((1 / 2 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) * π - row5II1.ang 7)) + (0))))))))) = ((4 : ℚ) : ℝ) * π
  push_cast
  linarith [row5II1_f1, row5II1_f2, row5II1_f3, row5II1_f4, row5II1_f5, row5II1_f7, row5II1_f8]

theorem row5II1_link : convexHull ℝ row5II1.cornerSet = row5II1.piece := by
  have h0 : framePt false ![(-2), 0, (-1 / 2)] = !₂[-(2), 0, -((1 / 4) * (2))] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h1 : framePt false ![0, 1, 0] = !₂[0, (1), 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h2 : framePt false ![2, 0, (1 / 2)] = !₂[(2), 0, (1 / 4) * (2)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h3 : framePt false ![(-2), 0, (7 / 2)] = !₂[-(2), 0, 2 * (3 / 2) + (1 / 4) * (2)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h4 : framePt false ![0, 1, 3] = !₂[0, (1), 2 * (3 / 2)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h5 : framePt false ![2, 0, (5 / 2)] = !₂[(2), 0, 2 * (3 / 2) - (1 / 4) * (2)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  show convexHull ℝ {z | ∃ v ∈ [![(-2), 0, (-1 / 2)], ![0, 1, 0], ![2, 0, (1 / 2)], ![(-2), 0, (7 / 2)], ![0, 1, 3], ![2, 0, (5 / 2)]], z = framePt false v} = goldberg5II1 2 1 (1 / 4) (3 / 2)
  unfold goldberg5II1
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, h0, h1, h2, h3, h4, h5]
  all_goals tauto

theorem row5II1_edges : ∀ e < row5II1.angs.length, row5II1.isEdge e = true → IsEdgeOf (convexHull ℝ row5II1.cornerSet)
    (row5II1.pt (row5II1.edge e).1) (row5II1.pt (row5II1.edge e).2.1) (row5II1.pt (row5II1.edge e).2.2.1) (row5II1.pt (row5II1.edge e).2.2.2) := by
  intro e hlt he
  have hl : row5II1.angs.length = 9 := rfl
  rw [hl] at hlt
  interval_cases e
  · exact row5II1.isEdgeOf_of 0 (by decide +kernel)
  · exact row5II1.isEdgeOf_of 1 (by decide +kernel)
  · exact row5II1.isEdgeOf_of 2 (by decide +kernel)
  · exact row5II1.isEdgeOf_of 3 (by decide +kernel)
  · exact row5II1.isEdgeOf_of 4 (by decide +kernel)
  · exact row5II1.isEdgeOf_of 5 (by decide +kernel)
  · exact row5II1.isEdgeOf_of 6 (by decide +kernel)
  · exact row5II1.isEdgeOf_of 7 (by decide +kernel)
  · exact row5II1.isEdgeOf_of 8 (by decide +kernel)

/-! ### 5-II-0 -/


theorem row5II0_l0 : row5II0.len 0 = ((1 / 2 : ℚ) : ℝ) * √((21 : ℚ) : ℝ) := row5II0.len_nf 0 (1 / 2) 21 (by decide +kernel)

theorem row5II0_l1 : row5II0.len 1 = ((1 / 2 : ℚ) : ℝ) * √((21 : ℚ) : ℝ) := row5II0.len_nf 1 (1 / 2) 21 (by decide +kernel)

theorem row5II0_l2 : row5II0.len 2 = ((1 : ℚ) : ℝ) * √((17 : ℚ) : ℝ) := row5II0.len_nf 2 1 17 (by decide +kernel)

theorem row5II0_l3 : row5II0.len 3 = ((1 / 2 : ℚ) : ℝ) * √((21 : ℚ) : ℝ) := row5II0.len_nf 3 (1 / 2) 21 (by decide +kernel)

theorem row5II0_l4 : row5II0.len 4 = ((1 / 2 : ℚ) : ℝ) * √((21 : ℚ) : ℝ) := row5II0.len_nf 4 (1 / 2) 21 (by decide +kernel)

theorem row5II0_l5 : row5II0.len 5 = ((1 : ℚ) : ℝ) * √((17 : ℚ) : ℝ) := row5II0.len_nf 5 1 17 (by decide +kernel)

theorem row5II0_l6 : row5II0.len 6 = ((2 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5II0.len_nf 6 2 1 (by decide +kernel)

theorem row5II0_l7 : row5II0.len 7 = ((1 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5II0.len_nf 7 1 1 (by decide +kernel)

theorem row5II0_a0 : row5II0.ang 0 = arccos (((8 / 21 : ℚ) : ℝ) / √((5440 / 441 : ℚ) : ℝ)) :=
  row5II0.ang_nf 0 (8 / 21) (5440 / 441) (by decide +kernel)

theorem row5II0_a1 : row5II0.ang 1 = arccos (((-4 / 21 : ℚ) : ℝ) / √((1360 / 441 : ℚ) : ℝ)) :=
  row5II0.ang_nf 1 (-4 / 21) (1360 / 441) (by decide +kernel)

theorem row5II0_a2 : row5II0.ang 2 = arccos (((0 : ℚ) : ℝ) / √((64 / 17 : ℚ) : ℝ)) :=
  row5II0.ang_nf 2 0 (64 / 17) (by decide +kernel)

theorem row5II0_a3 : row5II0.ang 3 = arccos (((8 / 21 : ℚ) : ℝ) / √((5440 / 441 : ℚ) : ℝ)) :=
  row5II0.ang_nf 3 (8 / 21) (5440 / 441) (by decide +kernel)

theorem row5II0_a4 : row5II0.ang 4 = arccos (((-4 / 21 : ℚ) : ℝ) / √((1360 / 441 : ℚ) : ℝ)) :=
  row5II0.ang_nf 4 (-4 / 21) (1360 / 441) (by decide +kernel)

theorem row5II0_a5 : row5II0.ang 5 = arccos (((0 : ℚ) : ℝ) / √((64 / 17 : ℚ) : ℝ)) :=
  row5II0.ang_nf 5 0 (64 / 17) (by decide +kernel)

theorem row5II0_a6 : row5II0.ang 6 = arccos (((8 : ℚ) : ℝ) / √((80 : ℚ) : ℝ)) :=
  row5II0.ang_nf 6 8 80 (by decide +kernel)

theorem row5II0_a7 : row5II0.ang 7 = arccos (((-3 : ℚ) : ℝ) / √((25 : ℚ) : ℝ)) :=
  row5II0.ang_nf 7 (-3) 25 (by decide +kernel)

theorem row5II0_f1 : row5II0.ang 1 = π - row5II0.ang 0 := by
  rw [row5II0_a1, row5II0_a0] <;> exact arccos_supp_of (by decide +kernel)

theorem row5II0_f2 : row5II0.ang 2 = π / 2 := by
  rw [row5II0_a2] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5II0_f3 : row5II0.ang 3 = row5II0.ang 0 := by
  rw [row5II0_a3, row5II0_a0] <;> exact arccos_eq_of (by decide +kernel)

theorem row5II0_f4 : row5II0.ang 4 = π - row5II0.ang 0 := by
  rw [row5II0_a4, row5II0_a0] <;> exact arccos_supp_of (by decide +kernel)

theorem row5II0_f5 : row5II0.ang 5 = π / 2 := by
  rw [row5II0_a5] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5II0_f7 : row5II0.ang 7 = π - 2 * row5II0.ang 6 := by
  rw [row5II0_a7, row5II0_a6] <;> exact arccos_dbl_of (by decide +kernel)

theorem row5II0_cL0 : row5II0.holds (true, 0) := by
  show row5II0.len 0 = row5II0.len 0
  rw [row5II0_l0] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5II0_cL1 : row5II0.holds (true, 1) := by
  show row5II0.len 1 = row5II0.len 0
  rw [row5II0_l0, row5II0_l1] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5II0_cL2 : row5II0.holds (true, 2) := by
  show row5II0.len 2 = row5II0.len 2
  rw [row5II0_l2] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5II0_nL3 : ¬ row5II0.holds (true, 3) := by
  show row5II0.len 3 ≠ row5II0.len 2
  rw [row5II0_l2, row5II0_l3]
  push_cast
  apply ne_of_sq_ne (by positivity) (by positivity)
  norm_num [mul_pow, div_pow]

theorem row5II0_cL4 : row5II0.holds (true, 4) := by
  show row5II0.len 4 = row5II0.len 0
  rw [row5II0_l0, row5II0_l4] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5II0_nL5 : ¬ row5II0.holds (true, 5) := by
  show row5II0.len 5 ≠ row5II0.len 0
  rw [row5II0_l0, row5II0_l5]
  push_cast
  apply ne_of_sq_ne (by positivity) (by positivity)
  norm_num [mul_pow, div_pow]

theorem row5II0_cL6 : row5II0.holds (true, 6) := by
  show row5II0.len 6 = (((2 : ℚ) : ℝ) * row5II0.len 7)
  rw [row5II0_l6, row5II0_l7] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5II0_cL7 : row5II0.holds (true, 7) := by
  show row5II0.len 7 = row5II0.len 7
  rw [row5II0_l7] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5II0_cL8 : row5II0.holds (true, 8) := by
  show row5II0.len 8 = ((0 : ℚ) : ℝ)
  rw [row5II0.len_eq, show row5II0.lenQ 8 = 0 by decide +kernel]; push_cast; simp

theorem row5II0_cA0 : row5II0.holds (false, 0) := by
  show row5II0.ang 0 = row5II0.ang 0
  (try push_cast)
  linarith [row5II0_f1, row5II0_f2, row5II0_f3, row5II0_f4, row5II0_f5, row5II0_f7]

theorem row5II0_cA1 : row5II0.holds (false, 1) := by
  show row5II0.ang 1 = (((1 : ℚ) : ℝ) * π - row5II0.ang 0)
  (try push_cast)
  linarith [row5II0_f1, row5II0_f2, row5II0_f3, row5II0_f4, row5II0_f5, row5II0_f7]

theorem row5II0_cA2 : row5II0.holds (false, 2) := by
  show row5II0.ang 2 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5II0_f1, row5II0_f2, row5II0_f3, row5II0_f4, row5II0_f5, row5II0_f7]

theorem row5II0_nA3 : ¬ row5II0.holds (false, 3) := by
  show row5II0.ang 3 ≠ (((1 : ℚ) : ℝ) * π - row5II0.ang 0)
  intro h
  push_cast at h
  have hn : row5II0.ang 0 ≠ π / 2 := by rw [row5II0_a0] <;> exact arccos_ne_pi_div_two_of (by decide +kernel)
  exact hn (by linarith [row5II0_f1, row5II0_f2, row5II0_f3, row5II0_f4, row5II0_f5, row5II0_f7, h])

theorem row5II0_nA4 : ¬ row5II0.holds (false, 4) := by
  show row5II0.ang 4 ≠ row5II0.ang 0
  intro h
  push_cast at h
  have hn : row5II0.ang 0 ≠ π / 2 := by rw [row5II0_a0] <;> exact arccos_ne_pi_div_two_of (by decide +kernel)
  exact hn (by linarith [row5II0_f1, row5II0_f2, row5II0_f3, row5II0_f4, row5II0_f5, row5II0_f7, h])

theorem row5II0_cA5 : row5II0.holds (false, 5) := by
  show row5II0.ang 5 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5II0_f1, row5II0_f2, row5II0_f3, row5II0_f4, row5II0_f5, row5II0_f7]

theorem row5II0_cA6 : row5II0.holds (false, 6) := by
  show row5II0.ang 6 = (((1 / 2 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) * π - row5II0.ang 7))
  (try push_cast)
  linarith [row5II0_f1, row5II0_f2, row5II0_f3, row5II0_f4, row5II0_f5, row5II0_f7]

theorem row5II0_cA7 : row5II0.holds (false, 7) := by
  show row5II0.ang 7 = (((1 : ℚ) : ℝ) * π - (((1 : ℚ) : ℝ) * π - row5II0.ang 7))
  (try push_cast)
  linarith [row5II0_f1, row5II0_f2, row5II0_f3, row5II0_f4, row5II0_f5, row5II0_f7]

theorem row5II0_cA8 : row5II0.holds (false, 8) := rfl

theorem row5II0_cells : ∀ c ∈ row5II0.cells, (row5II0.holds c ↔ (row5II0.sym, c) ∉ goldbergDisagreements) := by
  intro c hc
  rw [show row5II0.cells = [(true, 0), (true, 1), (true, 2), (true, 3), (true, 4), (true, 5), (true, 6), (true, 7), (true, 8), (false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 5), (false, 6), (false, 7), (false, 8)] by decide] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true row5II0_cL0 (by decide)
  · exact iff_of_true row5II0_cL1 (by decide)
  · exact iff_of_true row5II0_cL2 (by decide)
  · exact iff_of_false row5II0_nL3 (by decide)
  · exact iff_of_true row5II0_cL4 (by decide)
  · exact iff_of_false row5II0_nL5 (by decide)
  · exact iff_of_true row5II0_cL6 (by decide)
  · exact iff_of_true row5II0_cL7 (by decide)
  · exact iff_of_true row5II0_cL8 (by decide)
  · exact iff_of_true row5II0_cA0 (by decide)
  · exact iff_of_true row5II0_cA1 (by decide)
  · exact iff_of_true row5II0_cA2 (by decide)
  · exact iff_of_false row5II0_nA3 (by decide)
  · exact iff_of_false row5II0_nA4 (by decide)
  · exact iff_of_true row5II0_cA5 (by decide)
  · exact iff_of_true row5II0_cA6 (by decide)
  · exact iff_of_true row5II0_cA7 (by decide)
  · exact iff_of_true row5II0_cA8 (by decide)

theorem row5II0_sum : row5II0.angleSum = row5II0.trueSum.eval row5II0.adefs row5II0.ang := by
  show row5II0.ang 0 + (row5II0.ang 1 + (row5II0.ang 2 + (row5II0.ang 3 + (row5II0.ang 4 + (row5II0.ang 5 + (row5II0.ang 6 + (row5II0.ang 7 + (0)))))))) = (((4 : ℚ) : ℝ) * π - (((1 / 2 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) * π - row5II0.ang 7)))
  push_cast
  linarith [row5II0_f1, row5II0_f2, row5II0_f3, row5II0_f4, row5II0_f5, row5II0_f7]

theorem row5II0_psum : (row5II0.angleSum = row5II0.printedSum.eval row5II0.adefs row5II0.ang ↔ row5II0.sym ≠ "5-VIII-0") := by
  refine iff_of_true ?_ (by decide)
  show row5II0.ang 0 + (row5II0.ang 1 + (row5II0.ang 2 + (row5II0.ang 3 + (row5II0.ang 4 + (row5II0.ang 5 + (row5II0.ang 6 + (row5II0.ang 7 + (0)))))))) = (((4 : ℚ) : ℝ) * π - (((1 / 2 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) * π - row5II0.ang 7)))
  push_cast
  linarith [row5II0_f1, row5II0_f2, row5II0_f3, row5II0_f4, row5II0_f5, row5II0_f7]

theorem row5II0_rowsum : (row5II0.rowSum = row5II0.printedSum.eval row5II0.adefs row5II0.ang ↔ row5II0.sym ∉ ["5-I", "5-VIII-0"]) := by
  refine iff_of_true ?_ (by decide)
  show row5II0.ang 0 + ((((1 : ℚ) : ℝ) * π - row5II0.ang 0) + (((1 / 2 : ℚ) : ℝ) * π + ((((1 : ℚ) : ℝ) * π - row5II0.ang 0) + (row5II0.ang 0 + (((1 / 2 : ℚ) : ℝ) * π + ((((1 / 2 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) * π - row5II0.ang 7)) + ((((1 : ℚ) : ℝ) * π - (((1 : ℚ) : ℝ) * π - row5II0.ang 7)) + (0 + (0))))))))) = (((4 : ℚ) : ℝ) * π - (((1 / 2 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) * π - row5II0.ang 7)))
  push_cast
  linarith [row5II0_f1, row5II0_f2, row5II0_f3, row5II0_f4, row5II0_f5, row5II0_f7]

theorem row5II0_link : convexHull ℝ row5II0.cornerSet = row5II0.piece := by
  have h0 : framePt false ![(-2), 0, (-1 / 2)] = !₂[-(2), 0, -((1 / 4) * (2))] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h1 : framePt false ![0, 1, 0] = !₂[0, (1), 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h2 : framePt false ![2, 0, (1 / 2)] = !₂[(2), 0, (1 / 4) * (2)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h3 : framePt false ![(-2), 0, (3 / 2)] = !₂[-(2), 0, 3 * ((1 / 4) * (2))] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h4 : framePt false ![0, 1, 1] = !₂[0, (1), 2 * ((1 / 4) * (2))] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h5 : framePt false ![2, 0, (1 / 2)] = !₂[(2), 0, (1 / 4) * (2)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  show convexHull ℝ {z | ∃ v ∈ [![(-2), 0, (-1 / 2)], ![0, 1, 0], ![2, 0, (1 / 2)], ![(-2), 0, (3 / 2)], ![0, 1, 1], ![2, 0, (1 / 2)]], z = framePt false v} = goldberg5II0 2 1 (1 / 4)
  unfold goldberg5II0
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, h0, h1, h2, h3, h4, h5]
  all_goals tauto

theorem row5II0_edges : ∀ e < row5II0.angs.length, row5II0.isEdge e = true → IsEdgeOf (convexHull ℝ row5II0.cornerSet)
    (row5II0.pt (row5II0.edge e).1) (row5II0.pt (row5II0.edge e).2.1) (row5II0.pt (row5II0.edge e).2.2.1) (row5II0.pt (row5II0.edge e).2.2.2) := by
  intro e hlt he
  have hl : row5II0.angs.length = 9 := rfl
  rw [hl] at hlt
  interval_cases e
  · exact row5II0.isEdgeOf_of 0 (by decide +kernel)
  · exact row5II0.isEdgeOf_of 1 (by decide +kernel)
  · exact row5II0.isEdgeOf_of 2 (by decide +kernel)
  · exact row5II0.isEdgeOf_of 3 (by decide +kernel)
  · exact row5II0.isEdgeOf_of 4 (by decide +kernel)
  · exact row5II0.isEdgeOf_of 5 (by decide +kernel)
  · exact row5II0.isEdgeOf_of 6 (by decide +kernel)
  · exact row5II0.isEdgeOf_of 7 (by decide +kernel)
  · exact absurd he (by decide)

/-! ### 5-III -/


theorem row5III_l0 : row5III.len 0 = ((1 : ℚ) : ℝ) * √((11 : ℚ) : ℝ) := row5III.len_nf 0 1 11 (by decide +kernel)

theorem row5III_l1 : row5III.len 1 = ((1 : ℚ) : ℝ) * √((11 : ℚ) : ℝ) := row5III.len_nf 1 1 11 (by decide +kernel)

theorem row5III_l2 : row5III.len 2 = ((1 : ℚ) : ℝ) * √((11 : ℚ) : ℝ) := row5III.len_nf 2 1 11 (by decide +kernel)

theorem row5III_l3 : row5III.len 3 = ((1 : ℚ) : ℝ) * √((11 : ℚ) : ℝ) := row5III.len_nf 3 1 11 (by decide +kernel)

theorem row5III_l4 : row5III.len 4 = ((5 / 2 : ℚ) : ℝ) * √((3 : ℚ) : ℝ) := row5III.len_nf 4 (5 / 2) 3 (by decide +kernel)

theorem row5III_l5 : row5III.len 5 = ((1 / 2 : ℚ) : ℝ) * √((19 : ℚ) : ℝ) := row5III.len_nf 5 (1 / 2) 19 (by decide +kernel)

theorem row5III_l6 : row5III.len 6 = ((1 / 2 : ℚ) : ℝ) * √((19 : ℚ) : ℝ) := row5III.len_nf 6 (1 / 2) 19 (by decide +kernel)

theorem row5III_l7 : row5III.len 7 = ((1 / 2 : ℚ) : ℝ) * √((19 : ℚ) : ℝ) := row5III.len_nf 7 (1 / 2) 19 (by decide +kernel)

theorem row5III_a0 : row5III.ang 0 = arccos (((50 / 11 : ℚ) : ℝ) / √((3600 / 121 : ℚ) : ℝ)) :=
  row5III.ang_nf 0 (50 / 11) (3600 / 121) (by decide +kernel)

theorem row5III_a1 : row5III.ang 1 = arccos (((2 : ℚ) : ℝ) / √((144 / 11 : ℚ) : ℝ)) :=
  row5III.ang_nf 1 2 (144 / 11) (by decide +kernel)

theorem row5III_a2 : row5III.ang 2 = arccos (((2 : ℚ) : ℝ) / √((144 / 11 : ℚ) : ℝ)) :=
  row5III.ang_nf 2 2 (144 / 11) (by decide +kernel)

theorem row5III_a3 : row5III.ang 3 = arccos (((50 / 11 : ℚ) : ℝ) / √((3600 / 121 : ℚ) : ℝ)) :=
  row5III.ang_nf 3 (50 / 11) (3600 / 121) (by decide +kernel)

theorem row5III_a4 : row5III.ang 4 = arccos (((-4 / 3 : ℚ) : ℝ) / √((64 / 9 : ℚ) : ℝ)) :=
  row5III.ang_nf 4 (-4 / 3) (64 / 9) (by decide +kernel)

theorem row5III_a5 : row5III.ang 5 = arccos (((-100 / 19 : ℚ) : ℝ) / √((17600 / 361 : ℚ) : ℝ)) :=
  row5III.ang_nf 5 (-100 / 19) (17600 / 361) (by decide +kernel)

theorem row5III_a6 : row5III.ang 6 = arccos (((12 / 19 : ℚ) : ℝ) / √((7744 / 361 : ℚ) : ℝ)) :=
  row5III.ang_nf 6 (12 / 19) (7744 / 361) (by decide +kernel)

theorem row5III_a7 : row5III.ang 7 = arccos (((-100 / 19 : ℚ) : ℝ) / √((17600 / 361 : ℚ) : ℝ)) :=
  row5III.ang_nf 7 (-100 / 19) (17600 / 361) (by decide +kernel)

theorem row5III_f1 : row5III.ang 1 + row5III.ang 0 = π / 2 := by
  rw [row5III_a1, row5III_a0] <;> exact arccos_comp_of (by decide +kernel)

theorem row5III_f2 : row5III.ang 2 + row5III.ang 0 = π / 2 := by
  rw [row5III_a2, row5III_a0] <;> exact arccos_comp_of (by decide +kernel)

theorem row5III_f3 : row5III.ang 3 = row5III.ang 0 := by
  rw [row5III_a3, row5III_a0] <;> exact arccos_eq_of (by decide +kernel)

theorem row5III_f4 : row5III.ang 4 = 2 * π / 3 := by
  rw [row5III_a4] <;> exact arccos_two_pi_div_three_of (by decide +kernel)

theorem row5III_f6 : row5III.ang 6 = 2 * π - 2 * row5III.ang 5 := by
  rw [row5III_a6, row5III_a5] <;> exact arccos_dbl2_of (by decide +kernel)

theorem row5III_f7 : row5III.ang 7 = row5III.ang 5 := by
  rw [row5III_a7, row5III_a5] <;> exact arccos_eq_of (by decide +kernel)

theorem row5III_cL0 : row5III.holds (true, 0) := by
  show row5III.len 0 = row5III.len 0
  rw [row5III_l0] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5III_cL1 : row5III.holds (true, 1) := by
  show row5III.len 1 = row5III.len 0
  rw [row5III_l0, row5III_l1] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5III_cL2 : row5III.holds (true, 2) := by
  show row5III.len 2 = row5III.len 0
  rw [row5III_l0, row5III_l2] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5III_cL3 : row5III.holds (true, 3) := by
  show row5III.len 3 = row5III.len 0
  rw [row5III_l0, row5III_l3] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5III_cL4 : row5III.holds (true, 4) := by
  show row5III.len 4 = row5III.len 4
  rw [row5III_l4] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5III_cL5 : row5III.holds (true, 5) := by
  show row5III.len 5 = row5III.len 5
  rw [row5III_l5] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5III_cL6 : row5III.holds (true, 6) := by
  show row5III.len 6 = row5III.len 6
  rw [row5III_l6] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5III_cL7 : row5III.holds (true, 7) := by
  show row5III.len 7 = row5III.len 5
  rw [row5III_l5, row5III_l7] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5III_cA0 : row5III.holds (false, 0) := by
  show row5III.ang 0 = (((1 / 4 : ℚ) : ℝ) * π - (((1 / 4 : ℚ) : ℝ) * π - row5III.ang 0))
  (try push_cast)
  linarith [row5III_f1, row5III_f2, row5III_f3, row5III_f4, row5III_f6, row5III_f7]

theorem row5III_nA1 : ¬ row5III.holds (false, 1) := by
  show row5III.ang 1 ≠ (((1 / 4 : ℚ) : ℝ) * π - (((1 / 4 : ℚ) : ℝ) * π - row5III.ang 0))
  intro h
  push_cast at h
  have hc : arccos (((1 : ℚ) : ℝ) / √((2 : ℚ) : ℝ)) = π / 4 := arccos_pi_div_four_of (by decide +kernel)
  have hn : row5III.ang 0 ≠ π / 4 := by
    rw [row5III_a0, ← hc] <;> exact arccos_ne_of (by decide +kernel)
  exact hn (by linarith [row5III_f1, row5III_f2, row5III_f3, row5III_f4, row5III_f6, row5III_f7, h])

theorem row5III_cA2 : row5III.holds (false, 2) := by
  show row5III.ang 2 = (((1 / 4 : ℚ) : ℝ) * π + (((1 / 4 : ℚ) : ℝ) * π - row5III.ang 0))
  (try push_cast)
  linarith [row5III_f1, row5III_f2, row5III_f3, row5III_f4, row5III_f6, row5III_f7]

theorem row5III_nA3 : ¬ row5III.holds (false, 3) := by
  show row5III.ang 3 ≠ (((1 / 4 : ℚ) : ℝ) * π + (((1 / 4 : ℚ) : ℝ) * π - row5III.ang 0))
  intro h
  push_cast at h
  have hc : arccos (((1 : ℚ) : ℝ) / √((2 : ℚ) : ℝ)) = π / 4 := arccos_pi_div_four_of (by decide +kernel)
  have hn : row5III.ang 0 ≠ π / 4 := by
    rw [row5III_a0, ← hc] <;> exact arccos_ne_of (by decide +kernel)
  exact hn (by linarith [row5III_f1, row5III_f2, row5III_f3, row5III_f4, row5III_f6, row5III_f7, h])

theorem row5III_cA4 : row5III.holds (false, 4) := by
  show row5III.ang 4 = ((2 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5III_f1, row5III_f2, row5III_f3, row5III_f4, row5III_f6, row5III_f7]

theorem row5III_cA5 : row5III.holds (false, 5) := by
  show row5III.ang 5 = (((1 : ℚ) : ℝ) * π - (((1 : ℚ) : ℝ) * π - row5III.ang 5))
  (try push_cast)
  linarith [row5III_f1, row5III_f2, row5III_f3, row5III_f4, row5III_f6, row5III_f7]

theorem row5III_cA6 : row5III.holds (false, 6) := by
  show row5III.ang 6 = (((2 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) * π - row5III.ang 5))
  (try push_cast)
  linarith [row5III_f1, row5III_f2, row5III_f3, row5III_f4, row5III_f6, row5III_f7]

theorem row5III_cA7 : row5III.holds (false, 7) := by
  show row5III.ang 7 = (((1 : ℚ) : ℝ) * π - (((1 : ℚ) : ℝ) * π - row5III.ang 5))
  (try push_cast)
  linarith [row5III_f1, row5III_f2, row5III_f3, row5III_f4, row5III_f6, row5III_f7]

theorem row5III_cells : ∀ c ∈ row5III.cells, (row5III.holds c ↔ (row5III.sym, c) ∉ goldbergDisagreements) := by
  intro c hc
  rw [show row5III.cells = [(true, 0), (true, 1), (true, 2), (true, 3), (true, 4), (true, 5), (true, 6), (true, 7), (false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 5), (false, 6), (false, 7)] by decide] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true row5III_cL0 (by decide)
  · exact iff_of_true row5III_cL1 (by decide)
  · exact iff_of_true row5III_cL2 (by decide)
  · exact iff_of_true row5III_cL3 (by decide)
  · exact iff_of_true row5III_cL4 (by decide)
  · exact iff_of_true row5III_cL5 (by decide)
  · exact iff_of_true row5III_cL6 (by decide)
  · exact iff_of_true row5III_cL7 (by decide)
  · exact iff_of_true row5III_cA0 (by decide)
  · exact iff_of_false row5III_nA1 (by decide)
  · exact iff_of_true row5III_cA2 (by decide)
  · exact iff_of_false row5III_nA3 (by decide)
  · exact iff_of_true row5III_cA4 (by decide)
  · exact iff_of_true row5III_cA5 (by decide)
  · exact iff_of_true row5III_cA6 (by decide)
  · exact iff_of_true row5III_cA7 (by decide)

theorem row5III_sum : row5III.angleSum = row5III.trueSum.eval row5III.adefs row5III.ang := by
  show row5III.ang 0 + (row5III.ang 1 + (row5III.ang 2 + (row5III.ang 3 + (row5III.ang 4 + (row5III.ang 5 + (row5III.ang 6 + (row5III.ang 7 + (0)))))))) = ((11 / 3 : ℚ) : ℝ) * π
  push_cast
  linarith [row5III_f1, row5III_f2, row5III_f3, row5III_f4, row5III_f6, row5III_f7]

theorem row5III_psum : (row5III.angleSum = row5III.printedSum.eval row5III.adefs row5III.ang ↔ row5III.sym ≠ "5-VIII-0") := by
  refine iff_of_true ?_ (by decide)
  show row5III.ang 0 + (row5III.ang 1 + (row5III.ang 2 + (row5III.ang 3 + (row5III.ang 4 + (row5III.ang 5 + (row5III.ang 6 + (row5III.ang 7 + (0)))))))) = ((11 / 3 : ℚ) : ℝ) * π
  push_cast
  linarith [row5III_f1, row5III_f2, row5III_f3, row5III_f4, row5III_f6, row5III_f7]

theorem row5III_rowsum : (row5III.rowSum = row5III.printedSum.eval row5III.adefs row5III.ang ↔ row5III.sym ∉ ["5-I", "5-VIII-0"]) := by
  refine iff_of_true ?_ (by decide)
  show (((1 / 4 : ℚ) : ℝ) * π - (((1 / 4 : ℚ) : ℝ) * π - row5III.ang 0)) + ((((1 / 4 : ℚ) : ℝ) * π - (((1 / 4 : ℚ) : ℝ) * π - row5III.ang 0)) + ((((1 / 4 : ℚ) : ℝ) * π + (((1 / 4 : ℚ) : ℝ) * π - row5III.ang 0)) + ((((1 / 4 : ℚ) : ℝ) * π + (((1 / 4 : ℚ) : ℝ) * π - row5III.ang 0)) + (((2 / 3 : ℚ) : ℝ) * π + ((((1 : ℚ) : ℝ) * π - (((1 : ℚ) : ℝ) * π - row5III.ang 5)) + ((((2 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) * π - row5III.ang 5)) + ((((1 : ℚ) : ℝ) * π - (((1 : ℚ) : ℝ) * π - row5III.ang 5)) + (0)))))))) = ((11 / 3 : ℚ) : ℝ) * π
  push_cast
  linarith [row5III_f1, row5III_f2, row5III_f3, row5III_f4, row5III_f6, row5III_f7]

theorem row5III_link : convexHull ℝ row5III.cornerSet = row5III.piece := by
  have h0 : framePt false ![0, 0, 0] = !₂[0, 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h1 : framePt false ![3, 1, 1] = !₂[(3), (1), (1)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h2 : framePt false ![4, 4, 2] = !₂[(3) + (1), (3) + (1), 2 * (1)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h3 : framePt false ![1, 3, 1] = !₂[(1), (3), (1)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h4 : framePt false ![(5 / 2), (5 / 2), (5 / 2)] = !₂[((3) + 2 * (1)) / 2, ((3) + 2 * (1)) / 2, ((3) + 2 * (1)) / 2] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  show convexHull ℝ {z | ∃ v ∈ [![0, 0, 0], ![3, 1, 1], ![4, 4, 2], ![1, 3, 1], ![(5 / 2), (5 / 2), (5 / 2)]], z = framePt false v} = goldberg5III 3 1
  unfold goldberg5III
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, h0, h1, h2, h3, h4]
  all_goals tauto

theorem row5III_edges : ∀ e < row5III.angs.length, row5III.isEdge e = true → IsEdgeOf (convexHull ℝ row5III.cornerSet)
    (row5III.pt (row5III.edge e).1) (row5III.pt (row5III.edge e).2.1) (row5III.pt (row5III.edge e).2.2.1) (row5III.pt (row5III.edge e).2.2.2) := by
  intro e hlt he
  have hl : row5III.angs.length = 8 := rfl
  rw [hl] at hlt
  interval_cases e
  · exact row5III.isEdgeOf_of 0 (by decide +kernel)
  · exact row5III.isEdgeOf_of 1 (by decide +kernel)
  · exact row5III.isEdgeOf_of 2 (by decide +kernel)
  · exact row5III.isEdgeOf_of 3 (by decide +kernel)
  · exact row5III.isEdgeOf_of 4 (by decide +kernel)
  · exact row5III.isEdgeOf_of 5 (by decide +kernel)
  · exact row5III.isEdgeOf_of 6 (by decide +kernel)
  · exact row5III.isEdgeOf_of 7 (by decide +kernel)

/-! ### 5-IV -/


theorem row5IV_l0 : row5IV.len 0 = ((1 : ℚ) : ℝ) * √((11 : ℚ) : ℝ) := row5IV.len_nf 0 1 11 (by decide +kernel)

theorem row5IV_l1 : row5IV.len 1 = ((1 : ℚ) : ℝ) * √((11 : ℚ) : ℝ) := row5IV.len_nf 1 1 11 (by decide +kernel)

theorem row5IV_l2 : row5IV.len 2 = ((1 : ℚ) : ℝ) * √((11 : ℚ) : ℝ) := row5IV.len_nf 2 1 11 (by decide +kernel)

theorem row5IV_l3 : row5IV.len 3 = ((1 : ℚ) : ℝ) * √((11 : ℚ) : ℝ) := row5IV.len_nf 3 1 11 (by decide +kernel)

theorem row5IV_l4 : row5IV.len 4 = ((5 : ℚ) : ℝ) * √((3 : ℚ) : ℝ) := row5IV.len_nf 4 5 3 (by decide +kernel)

theorem row5IV_l5 : row5IV.len 5 = ((6 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5IV.len_nf 5 6 1 (by decide +kernel)

theorem row5IV_l6 : row5IV.len 6 = ((1 : ℚ) : ℝ) * √((11 : ℚ) : ℝ) := row5IV.len_nf 6 1 11 (by decide +kernel)

theorem row5IV_l7 : row5IV.len 7 = ((6 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5IV.len_nf 7 6 1 (by decide +kernel)

theorem row5IV_a0 : row5IV.ang 0 = arccos (((100 / 11 : ℚ) : ℝ) / √((14400 / 121 : ℚ) : ℝ)) :=
  row5IV.ang_nf 0 (100 / 11) (14400 / 121) (by decide +kernel)

theorem row5IV_a1 : row5IV.ang 1 = arccos (((-28 / 11 : ℚ) : ℝ) / √((5184 / 121 : ℚ) : ℝ)) :=
  row5IV.ang_nf 1 (-28 / 11) (5184 / 121) (by decide +kernel)

theorem row5IV_a2 : row5IV.ang 2 = arccos (((-28 / 11 : ℚ) : ℝ) / √((5184 / 121 : ℚ) : ℝ)) :=
  row5IV.ang_nf 2 (-28 / 11) (5184 / 121) (by decide +kernel)

theorem row5IV_a3 : row5IV.ang 3 = arccos (((100 / 11 : ℚ) : ℝ) / √((14400 / 121 : ℚ) : ℝ)) :=
  row5IV.ang_nf 3 (100 / 11) (14400 / 121) (by decide +kernel)

theorem row5IV_a4 : row5IV.ang 4 = arccos (((-4 / 3 : ℚ) : ℝ) / √((64 / 9 : ℚ) : ℝ)) :=
  row5IV.ang_nf 4 (-4 / 3) (64 / 9) (by decide +kernel)

theorem row5IV_a5 : row5IV.ang 5 = arccos (((0 : ℚ) : ℝ) / √((100 / 9 : ℚ) : ℝ)) :=
  row5IV.ang_nf 5 0 (100 / 9) (by decide +kernel)

theorem row5IV_a6 : row5IV.ang 6 = arccos (((28 / 11 : ℚ) : ℝ) / √((5184 / 121 : ℚ) : ℝ)) :=
  row5IV.ang_nf 6 (28 / 11) (5184 / 121) (by decide +kernel)

theorem row5IV_a7 : row5IV.ang 7 = arccos (((0 : ℚ) : ℝ) / √((100 / 9 : ℚ) : ℝ)) :=
  row5IV.ang_nf 7 0 (100 / 9) (by decide +kernel)

theorem row5IV_f1 : row5IV.ang 1 = π - 2 * row5IV.ang 0 := by
  rw [row5IV_a1, row5IV_a0] <;> exact arccos_dbl_of (by decide +kernel)

theorem row5IV_f2 : row5IV.ang 2 = π - 2 * row5IV.ang 0 := by
  rw [row5IV_a2, row5IV_a0] <;> exact arccos_dbl_of (by decide +kernel)

theorem row5IV_f3 : row5IV.ang 3 = row5IV.ang 0 := by
  rw [row5IV_a3, row5IV_a0] <;> exact arccos_eq_of (by decide +kernel)

theorem row5IV_f4 : row5IV.ang 4 = 2 * π / 3 := by
  rw [row5IV_a4] <;> exact arccos_two_pi_div_three_of (by decide +kernel)

theorem row5IV_f5 : row5IV.ang 5 = π / 2 := by
  rw [row5IV_a5] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5IV_f6 : row5IV.ang 6 = π - row5IV.ang 1 := by
  rw [row5IV_a6, row5IV_a1] <;> exact arccos_supp_of (by decide +kernel)

theorem row5IV_f7 : row5IV.ang 7 = π / 2 := by
  rw [row5IV_a7] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5IV_cL0 : row5IV.holds (true, 0) := by
  show row5IV.len 0 = row5IV.len 0
  rw [row5IV_l0] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5IV_cL1 : row5IV.holds (true, 1) := by
  show row5IV.len 1 = row5IV.len 0
  rw [row5IV_l0, row5IV_l1] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5IV_cL2 : row5IV.holds (true, 2) := by
  show row5IV.len 2 = row5IV.len 0
  rw [row5IV_l0, row5IV_l2] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5IV_cL3 : row5IV.holds (true, 3) := by
  show row5IV.len 3 = row5IV.len 0
  rw [row5IV_l0, row5IV_l3] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5IV_cA0 : row5IV.holds (false, 0) := by
  show row5IV.ang 0 = (((1 / 2 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) * π - row5IV.ang 1))
  (try push_cast)
  linarith [row5IV_f1, row5IV_f2, row5IV_f3, row5IV_f4, row5IV_f5, row5IV_f6, row5IV_f7]

theorem row5IV_cA1 : row5IV.holds (false, 1) := by
  show row5IV.ang 1 = row5IV.ang 1
  (try push_cast)
  linarith [row5IV_f1, row5IV_f2, row5IV_f3, row5IV_f4, row5IV_f5, row5IV_f6, row5IV_f7]

theorem row5IV_cA2 : row5IV.holds (false, 2) := by
  show row5IV.ang 2 = row5IV.ang 1
  (try push_cast)
  linarith [row5IV_f1, row5IV_f2, row5IV_f3, row5IV_f4, row5IV_f5, row5IV_f6, row5IV_f7]

theorem row5IV_cA3 : row5IV.holds (false, 3) := by
  show row5IV.ang 3 = (((1 / 2 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) * π - row5IV.ang 1))
  (try push_cast)
  linarith [row5IV_f1, row5IV_f2, row5IV_f3, row5IV_f4, row5IV_f5, row5IV_f6, row5IV_f7]

theorem row5IV_cA4 : row5IV.holds (false, 4) := by
  show row5IV.ang 4 = ((2 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5IV_f1, row5IV_f2, row5IV_f3, row5IV_f4, row5IV_f5, row5IV_f6, row5IV_f7]

theorem row5IV_cA5 : row5IV.holds (false, 5) := by
  show row5IV.ang 5 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5IV_f1, row5IV_f2, row5IV_f3, row5IV_f4, row5IV_f5, row5IV_f6, row5IV_f7]

theorem row5IV_cA6 : row5IV.holds (false, 6) := by
  show row5IV.ang 6 = (((1 : ℚ) : ℝ) * π - row5IV.ang 1)
  (try push_cast)
  linarith [row5IV_f1, row5IV_f2, row5IV_f3, row5IV_f4, row5IV_f5, row5IV_f6, row5IV_f7]

theorem row5IV_cA7 : row5IV.holds (false, 7) := by
  show row5IV.ang 7 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5IV_f1, row5IV_f2, row5IV_f3, row5IV_f4, row5IV_f5, row5IV_f6, row5IV_f7]

theorem row5IV_cells : ∀ c ∈ row5IV.cells, (row5IV.holds c ↔ (row5IV.sym, c) ∉ goldbergDisagreements) := by
  intro c hc
  rw [show row5IV.cells = [(true, 0), (true, 1), (true, 2), (true, 3), (false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 5), (false, 6), (false, 7)] by decide] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true row5IV_cL0 (by decide)
  · exact iff_of_true row5IV_cL1 (by decide)
  · exact iff_of_true row5IV_cL2 (by decide)
  · exact iff_of_true row5IV_cL3 (by decide)
  · exact iff_of_true row5IV_cA0 (by decide)
  · exact iff_of_true row5IV_cA1 (by decide)
  · exact iff_of_true row5IV_cA2 (by decide)
  · exact iff_of_true row5IV_cA3 (by decide)
  · exact iff_of_true row5IV_cA4 (by decide)
  · exact iff_of_true row5IV_cA5 (by decide)
  · exact iff_of_true row5IV_cA6 (by decide)
  · exact iff_of_true row5IV_cA7 (by decide)

theorem row5IV_sum : row5IV.angleSum = row5IV.trueSum.eval row5IV.adefs row5IV.ang := by
  show row5IV.ang 0 + (row5IV.ang 1 + (row5IV.ang 2 + (row5IV.ang 3 + (row5IV.ang 4 + (row5IV.ang 5 + (row5IV.ang 6 + (row5IV.ang 7 + (0)))))))) = ((11 / 3 : ℚ) : ℝ) * π
  push_cast
  linarith [row5IV_f1, row5IV_f2, row5IV_f3, row5IV_f4, row5IV_f5, row5IV_f6, row5IV_f7]

theorem row5IV_psum : (row5IV.angleSum = row5IV.printedSum.eval row5IV.adefs row5IV.ang ↔ row5IV.sym ≠ "5-VIII-0") := by
  refine iff_of_true ?_ (by decide)
  show row5IV.ang 0 + (row5IV.ang 1 + (row5IV.ang 2 + (row5IV.ang 3 + (row5IV.ang 4 + (row5IV.ang 5 + (row5IV.ang 6 + (row5IV.ang 7 + (0)))))))) = ((11 / 3 : ℚ) : ℝ) * π
  push_cast
  linarith [row5IV_f1, row5IV_f2, row5IV_f3, row5IV_f4, row5IV_f5, row5IV_f6, row5IV_f7]

theorem row5IV_rowsum : (row5IV.rowSum = row5IV.printedSum.eval row5IV.adefs row5IV.ang ↔ row5IV.sym ∉ ["5-I", "5-VIII-0"]) := by
  refine iff_of_true ?_ (by decide)
  show (((1 / 2 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) * π - row5IV.ang 1)) + (row5IV.ang 1 + (row5IV.ang 1 + ((((1 / 2 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) * π - row5IV.ang 1)) + (((2 / 3 : ℚ) : ℝ) * π + (((1 / 2 : ℚ) : ℝ) * π + ((((1 : ℚ) : ℝ) * π - row5IV.ang 1) + (((1 / 2 : ℚ) : ℝ) * π + (0)))))))) = ((11 / 3 : ℚ) : ℝ) * π
  push_cast
  linarith [row5IV_f1, row5IV_f2, row5IV_f3, row5IV_f4, row5IV_f5, row5IV_f6, row5IV_f7]

theorem row5IV_link : convexHull ℝ row5IV.cornerSet = row5IV.piece := by
  have h0 : framePt false ![5, 5, 5] = !₂[(3) + 2 * (1), (3) + 2 * (1), (3) + 2 * (1)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h1 : framePt false ![4, 2, 4] = !₂[(3) + (1), 2 * (1), (3) + (1)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h2 : framePt false ![1, 1, 3] = !₂[(1), (1), (3)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h3 : framePt false ![2, 4, 4] = !₂[2 * (1), (3) + (1), (3) + (1)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h4 : framePt false ![0, 0, 0] = !₂[0, 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  show convexHull ℝ {z | ∃ v ∈ [![5, 5, 5], ![4, 2, 4], ![1, 1, 3], ![2, 4, 4], ![0, 0, 0]], z = framePt false v} = goldberg5IV 3 1
  unfold goldberg5IV
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, h0, h1, h2, h3, h4]
  all_goals tauto

theorem row5IV_edges : ∀ e < row5IV.angs.length, row5IV.isEdge e = true → IsEdgeOf (convexHull ℝ row5IV.cornerSet)
    (row5IV.pt (row5IV.edge e).1) (row5IV.pt (row5IV.edge e).2.1) (row5IV.pt (row5IV.edge e).2.2.1) (row5IV.pt (row5IV.edge e).2.2.2) := by
  intro e hlt he
  have hl : row5IV.angs.length = 8 := rfl
  rw [hl] at hlt
  interval_cases e
  · exact row5IV.isEdgeOf_of 0 (by decide +kernel)
  · exact row5IV.isEdgeOf_of 1 (by decide +kernel)
  · exact row5IV.isEdgeOf_of 2 (by decide +kernel)
  · exact row5IV.isEdgeOf_of 3 (by decide +kernel)
  · exact row5IV.isEdgeOf_of 4 (by decide +kernel)
  · exact row5IV.isEdgeOf_of 5 (by decide +kernel)
  · exact row5IV.isEdgeOf_of 6 (by decide +kernel)
  · exact row5IV.isEdgeOf_of 7 (by decide +kernel)

/-! ### 5-V -/


theorem row5V_l0 : row5V.len 0 = ((1 / 2 : ℚ) : ℝ) * √((3 : ℚ) : ℝ) := row5V.len_nf 0 (1 / 2) 3 (by decide +kernel)

theorem row5V_l1 : row5V.len 1 = ((1 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5V.len_nf 1 1 1 (by decide +kernel)

theorem row5V_l2 : row5V.len 2 = ((1 / 2 : ℚ) : ℝ) * √((3 : ℚ) : ℝ) := row5V.len_nf 2 (1 / 2) 3 (by decide +kernel)

theorem row5V_l3 : row5V.len 3 = ((1 / 2 : ℚ) : ℝ) * √((3 : ℚ) : ℝ) := row5V.len_nf 3 (1 / 2) 3 (by decide +kernel)

theorem row5V_l4 : row5V.len 4 = ((1 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5V.len_nf 4 1 1 (by decide +kernel)

theorem row5V_l5 : row5V.len 5 = ((1 / 2 : ℚ) : ℝ) * √((3 : ℚ) : ℝ) := row5V.len_nf 5 (1 / 2) 3 (by decide +kernel)

theorem row5V_l6 : row5V.len 6 = ((2 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5V.len_nf 6 2 1 (by decide +kernel)

theorem row5V_l7 : row5V.len 7 = ((1 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5V.len_nf 7 1 1 (by decide +kernel)

theorem row5V_l8 : row5V.len 8 = ((1 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5V.len_nf 8 1 1 (by decide +kernel)

theorem row5V_a0 : row5V.ang 0 = arccos (((2 / 3 : ℚ) : ℝ) / √((16 / 9 : ℚ) : ℝ)) :=
  row5V.ang_nf 0 (2 / 3) (16 / 9) (by decide +kernel)

theorem row5V_a1 : row5V.ang 1 = arccos (((-1 / 2 : ℚ) : ℝ) / √((1 / 2 : ℚ) : ℝ)) :=
  row5V.ang_nf 1 (-1 / 2) (1 / 2) (by decide +kernel)

theorem row5V_a2 : row5V.ang 2 = arccos (((2 / 3 : ℚ) : ℝ) / √((16 / 9 : ℚ) : ℝ)) :=
  row5V.ang_nf 2 (2 / 3) (16 / 9) (by decide +kernel)

theorem row5V_a3 : row5V.ang 3 = arccos (((2 / 3 : ℚ) : ℝ) / √((16 / 9 : ℚ) : ℝ)) :=
  row5V.ang_nf 3 (2 / 3) (16 / 9) (by decide +kernel)

theorem row5V_a4 : row5V.ang 4 = arccos (((-1 / 2 : ℚ) : ℝ) / √((1 / 2 : ℚ) : ℝ)) :=
  row5V.ang_nf 4 (-1 / 2) (1 / 2) (by decide +kernel)

theorem row5V_a5 : row5V.ang 5 = arccos (((2 / 3 : ℚ) : ℝ) / √((16 / 9 : ℚ) : ℝ)) :=
  row5V.ang_nf 5 (2 / 3) (16 / 9) (by decide +kernel)

theorem row5V_a6 : row5V.ang 6 = arccos (((0 : ℚ) : ℝ) / √((1 / 4 : ℚ) : ℝ)) :=
  row5V.ang_nf 6 0 (1 / 4) (by decide +kernel)

theorem row5V_a7 : row5V.ang 7 = arccos (((1 / 2 : ℚ) : ℝ) / √((1 / 2 : ℚ) : ℝ)) :=
  row5V.ang_nf 7 (1 / 2) (1 / 2) (by decide +kernel)

theorem row5V_a8 : row5V.ang 8 = arccos (((1 / 2 : ℚ) : ℝ) / √((1 / 2 : ℚ) : ℝ)) :=
  row5V.ang_nf 8 (1 / 2) (1 / 2) (by decide +kernel)

theorem row5V_f0 : row5V.ang 0 = π / 3 := by
  rw [row5V_a0] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5V_f1 : row5V.ang 1 = 3 * π / 4 := by
  rw [row5V_a1] <;> exact arccos_three_pi_div_four_of (by decide +kernel)

theorem row5V_f2 : row5V.ang 2 = π / 3 := by
  rw [row5V_a2] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5V_f3 : row5V.ang 3 = π / 3 := by
  rw [row5V_a3] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5V_f4 : row5V.ang 4 = 3 * π / 4 := by
  rw [row5V_a4] <;> exact arccos_three_pi_div_four_of (by decide +kernel)

theorem row5V_f5 : row5V.ang 5 = π / 3 := by
  rw [row5V_a5] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5V_f6 : row5V.ang 6 = π / 2 := by
  rw [row5V_a6] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5V_f7 : row5V.ang 7 = π / 4 := by
  rw [row5V_a7] <;> exact arccos_pi_div_four_of (by decide +kernel)

theorem row5V_f8 : row5V.ang 8 = π / 4 := by
  rw [row5V_a8] <;> exact arccos_pi_div_four_of (by decide +kernel)

theorem row5V_cL0 : row5V.holds (true, 0) := by
  show row5V.len 0 = (((1 / 2 : ℚ) : ℝ) * √((3 : ℚ) : ℝ))
  rw [row5V_l0] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5V_cL1 : row5V.holds (true, 1) := by
  show row5V.len 1 = ((1 : ℚ) : ℝ)
  rw [row5V_l1] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5V_cL2 : row5V.holds (true, 2) := by
  show row5V.len 2 = (((1 / 2 : ℚ) : ℝ) * √((3 : ℚ) : ℝ))
  rw [row5V_l2] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5V_cL3 : row5V.holds (true, 3) := by
  show row5V.len 3 = (((1 / 2 : ℚ) : ℝ) * √((3 : ℚ) : ℝ))
  rw [row5V_l3] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5V_cL4 : row5V.holds (true, 4) := by
  show row5V.len 4 = ((1 : ℚ) : ℝ)
  rw [row5V_l4] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5V_cL5 : row5V.holds (true, 5) := by
  show row5V.len 5 = (((1 / 2 : ℚ) : ℝ) * √((3 : ℚ) : ℝ))
  rw [row5V_l5] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5V_cL6 : row5V.holds (true, 6) := by
  show row5V.len 6 = ((2 : ℚ) : ℝ)
  rw [row5V_l6] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5V_cL7 : row5V.holds (true, 7) := by
  show row5V.len 7 = ((1 : ℚ) : ℝ)
  rw [row5V_l7] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5V_cL8 : row5V.holds (true, 8) := by
  show row5V.len 8 = ((1 : ℚ) : ℝ)
  rw [row5V_l8] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5V_cA0 : row5V.holds (false, 0) := by
  show row5V.ang 0 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5V_f0, row5V_f1, row5V_f2, row5V_f3, row5V_f4, row5V_f5, row5V_f6, row5V_f7, row5V_f8]

theorem row5V_cA1 : row5V.holds (false, 1) := by
  show row5V.ang 1 = ((3 / 4 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5V_f0, row5V_f1, row5V_f2, row5V_f3, row5V_f4, row5V_f5, row5V_f6, row5V_f7, row5V_f8]

theorem row5V_cA2 : row5V.holds (false, 2) := by
  show row5V.ang 2 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5V_f0, row5V_f1, row5V_f2, row5V_f3, row5V_f4, row5V_f5, row5V_f6, row5V_f7, row5V_f8]

theorem row5V_cA3 : row5V.holds (false, 3) := by
  show row5V.ang 3 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5V_f0, row5V_f1, row5V_f2, row5V_f3, row5V_f4, row5V_f5, row5V_f6, row5V_f7, row5V_f8]

theorem row5V_cA4 : row5V.holds (false, 4) := by
  show row5V.ang 4 = ((3 / 4 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5V_f0, row5V_f1, row5V_f2, row5V_f3, row5V_f4, row5V_f5, row5V_f6, row5V_f7, row5V_f8]

theorem row5V_cA5 : row5V.holds (false, 5) := by
  show row5V.ang 5 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5V_f0, row5V_f1, row5V_f2, row5V_f3, row5V_f4, row5V_f5, row5V_f6, row5V_f7, row5V_f8]

theorem row5V_cA6 : row5V.holds (false, 6) := by
  show row5V.ang 6 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5V_f0, row5V_f1, row5V_f2, row5V_f3, row5V_f4, row5V_f5, row5V_f6, row5V_f7, row5V_f8]

theorem row5V_cA7 : row5V.holds (false, 7) := by
  show row5V.ang 7 = ((1 / 4 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5V_f0, row5V_f1, row5V_f2, row5V_f3, row5V_f4, row5V_f5, row5V_f6, row5V_f7, row5V_f8]

theorem row5V_cA8 : row5V.holds (false, 8) := by
  show row5V.ang 8 = ((1 / 4 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5V_f0, row5V_f1, row5V_f2, row5V_f3, row5V_f4, row5V_f5, row5V_f6, row5V_f7, row5V_f8]

theorem row5V_cells : ∀ c ∈ row5V.cells, (row5V.holds c ↔ (row5V.sym, c) ∉ goldbergDisagreements) := by
  intro c hc
  rw [show row5V.cells = [(true, 0), (true, 1), (true, 2), (true, 3), (true, 4), (true, 5), (true, 6), (true, 7), (true, 8), (false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 5), (false, 6), (false, 7), (false, 8)] by decide] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true row5V_cL0 (by decide)
  · exact iff_of_true row5V_cL1 (by decide)
  · exact iff_of_true row5V_cL2 (by decide)
  · exact iff_of_true row5V_cL3 (by decide)
  · exact iff_of_true row5V_cL4 (by decide)
  · exact iff_of_true row5V_cL5 (by decide)
  · exact iff_of_true row5V_cL6 (by decide)
  · exact iff_of_true row5V_cL7 (by decide)
  · exact iff_of_true row5V_cL8 (by decide)
  · exact iff_of_true row5V_cA0 (by decide)
  · exact iff_of_true row5V_cA1 (by decide)
  · exact iff_of_true row5V_cA2 (by decide)
  · exact iff_of_true row5V_cA3 (by decide)
  · exact iff_of_true row5V_cA4 (by decide)
  · exact iff_of_true row5V_cA5 (by decide)
  · exact iff_of_true row5V_cA6 (by decide)
  · exact iff_of_true row5V_cA7 (by decide)
  · exact iff_of_true row5V_cA8 (by decide)

theorem row5V_sum : row5V.angleSum = row5V.trueSum.eval row5V.adefs row5V.ang := by
  show row5V.ang 0 + (row5V.ang 1 + (row5V.ang 2 + (row5V.ang 3 + (row5V.ang 4 + (row5V.ang 5 + (row5V.ang 6 + (row5V.ang 7 + (row5V.ang 8 + (0))))))))) = ((23 / 6 : ℚ) : ℝ) * π
  push_cast
  linarith [row5V_f0, row5V_f1, row5V_f2, row5V_f3, row5V_f4, row5V_f5, row5V_f6, row5V_f7, row5V_f8]

theorem row5V_psum : (row5V.angleSum = row5V.printedSum.eval row5V.adefs row5V.ang ↔ row5V.sym ≠ "5-VIII-0") := by
  refine iff_of_true ?_ (by decide)
  show row5V.ang 0 + (row5V.ang 1 + (row5V.ang 2 + (row5V.ang 3 + (row5V.ang 4 + (row5V.ang 5 + (row5V.ang 6 + (row5V.ang 7 + (row5V.ang 8 + (0))))))))) = ((23 / 6 : ℚ) : ℝ) * π
  push_cast
  linarith [row5V_f0, row5V_f1, row5V_f2, row5V_f3, row5V_f4, row5V_f5, row5V_f6, row5V_f7, row5V_f8]

theorem row5V_rowsum : (row5V.rowSum = row5V.printedSum.eval row5V.adefs row5V.ang ↔ row5V.sym ∉ ["5-I", "5-VIII-0"]) := by
  refine iff_of_true ?_ (by decide)
  show ((1 / 3 : ℚ) : ℝ) * π + (((3 / 4 : ℚ) : ℝ) * π + (((1 / 3 : ℚ) : ℝ) * π + (((1 / 3 : ℚ) : ℝ) * π + (((3 / 4 : ℚ) : ℝ) * π + (((1 / 3 : ℚ) : ℝ) * π + (((1 / 2 : ℚ) : ℝ) * π + (((1 / 4 : ℚ) : ℝ) * π + (((1 / 4 : ℚ) : ℝ) * π + (0))))))))) = ((23 / 6 : ℚ) : ℝ) * π
  push_cast
  linarith [row5V_f0, row5V_f1, row5V_f2, row5V_f3, row5V_f4, row5V_f5, row5V_f6, row5V_f7, row5V_f8]

theorem row5V_link : convexHull ℝ row5V.cornerSet = row5V.piece := by
  have h0 : framePt false ![(-1), 0, 0] = !₂[-1, 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h1 : framePt false ![(-1 / 2), (1 / 2), (1 / 2)] = !₂[-1 / 2, 1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h2 : framePt false ![(-1 / 2), (-1 / 2), (1 / 2)] = !₂[-1 / 2, -1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h3 : framePt false ![1, 0, 0] = !₂[1, 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h4 : framePt false ![(1 / 2), (1 / 2), (1 / 2)] = !₂[1 / 2, 1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h5 : framePt false ![(1 / 2), (-1 / 2), (1 / 2)] = !₂[1 / 2, -1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  show convexHull ℝ {z | ∃ v ∈ [![(-1), 0, 0], ![(-1 / 2), (1 / 2), (1 / 2)], ![(-1 / 2), (-1 / 2), (1 / 2)], ![1, 0, 0], ![(1 / 2), (1 / 2), (1 / 2)], ![(1 / 2), (-1 / 2), (1 / 2)]], z = framePt false v} = goldberg5V
  unfold goldberg5V
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, h0, h1, h2, h3, h4, h5]
  all_goals tauto

theorem row5V_edges : ∀ e < row5V.angs.length, row5V.isEdge e = true → IsEdgeOf (convexHull ℝ row5V.cornerSet)
    (row5V.pt (row5V.edge e).1) (row5V.pt (row5V.edge e).2.1) (row5V.pt (row5V.edge e).2.2.1) (row5V.pt (row5V.edge e).2.2.2) := by
  intro e hlt he
  have hl : row5V.angs.length = 9 := rfl
  rw [hl] at hlt
  interval_cases e
  · exact row5V.isEdgeOf_of 0 (by decide +kernel)
  · exact row5V.isEdgeOf_of 1 (by decide +kernel)
  · exact row5V.isEdgeOf_of 2 (by decide +kernel)
  · exact row5V.isEdgeOf_of 3 (by decide +kernel)
  · exact row5V.isEdgeOf_of 4 (by decide +kernel)
  · exact row5V.isEdgeOf_of 5 (by decide +kernel)
  · exact row5V.isEdgeOf_of 6 (by decide +kernel)
  · exact row5V.isEdgeOf_of 7 (by decide +kernel)
  · exact row5V.isEdgeOf_of 8 (by decide +kernel)

/-! ### 5-VI-1 -/


theorem row5VI1_l0 : row5VI1.len 0 = ((1 / 2 : ℚ) : ℝ) * √((3 : ℚ) : ℝ) := row5VI1.len_nf 0 (1 / 2) 3 (by decide +kernel)

theorem row5VI1_l1 : row5VI1.len 1 = ((1 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VI1.len_nf 1 1 1 (by decide +kernel)

theorem row5VI1_l2 : row5VI1.len 2 = ((1 / 2 : ℚ) : ℝ) * √((3 : ℚ) : ℝ) := row5VI1.len_nf 2 (1 / 2) 3 (by decide +kernel)

theorem row5VI1_l3 : row5VI1.len 3 = ((1 / 6 : ℚ) : ℝ) * √((19 : ℚ) : ℝ) := row5VI1.len_nf 3 (1 / 6) 19 (by decide +kernel)

theorem row5VI1_l4 : row5VI1.len 4 = ((1 / 3 : ℚ) : ℝ) * √((10 : ℚ) : ℝ) := row5VI1.len_nf 4 (1 / 3) 10 (by decide +kernel)

theorem row5VI1_l5 : row5VI1.len 5 = ((1 / 6 : ℚ) : ℝ) * √((19 : ℚ) : ℝ) := row5VI1.len_nf 5 (1 / 6) 19 (by decide +kernel)

theorem row5VI1_l6 : row5VI1.len 6 = ((1 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VI1.len_nf 6 1 1 (by decide +kernel)

theorem row5VI1_l7 : row5VI1.len 7 = ((2 / 3 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VI1.len_nf 7 (2 / 3) 1 (by decide +kernel)

theorem row5VI1_l8 : row5VI1.len 8 = ((1 / 3 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VI1.len_nf 8 (1 / 3) 1 (by decide +kernel)

theorem row5VI1_a0 : row5VI1.ang 0 = arccos (((1 / 3 : ℚ) : ℝ) / √((4 / 9 : ℚ) : ℝ)) :=
  row5VI1.ang_nf 0 (1 / 3) (4 / 9) (by decide +kernel)

theorem row5VI1_a1 : row5VI1.ang 1 = arccos (((-1 / 3 : ℚ) : ℝ) / √((2 / 9 : ℚ) : ℝ)) :=
  row5VI1.ang_nf 1 (-1 / 3) (2 / 9) (by decide +kernel)

theorem row5VI1_a2 : row5VI1.ang 2 = arccos (((1 / 3 : ℚ) : ℝ) / √((4 / 9 : ℚ) : ℝ)) :=
  row5VI1.ang_nf 2 (1 / 3) (4 / 9) (by decide +kernel)

theorem row5VI1_a3 : row5VI1.ang 3 = arccos (((3 / 19 : ℚ) : ℝ) / √((180 / 361 : ℚ) : ℝ)) :=
  row5VI1.ang_nf 3 (3 / 19) (180 / 361) (by decide +kernel)

theorem row5VI1_a4 : row5VI1.ang 4 = arccos (((0 : ℚ) : ℝ) / √((1 / 10 : ℚ) : ℝ)) :=
  row5VI1.ang_nf 4 0 (1 / 10) (by decide +kernel)

theorem row5VI1_a5 : row5VI1.ang 5 = arccos (((-3 / 19 : ℚ) : ℝ) / √((180 / 361 : ℚ) : ℝ)) :=
  row5VI1.ang_nf 5 (-3 / 19) (180 / 361) (by decide +kernel)

theorem row5VI1_a6 : row5VI1.ang 6 = arccos (((0 : ℚ) : ℝ) / √((1 / 4 : ℚ) : ℝ)) :=
  row5VI1.ang_nf 6 0 (1 / 4) (by decide +kernel)

theorem row5VI1_a7 : row5VI1.ang 7 = arccos (((1 / 2 : ℚ) : ℝ) / √((1 / 2 : ℚ) : ℝ)) :=
  row5VI1.ang_nf 7 (1 / 2) (1 / 2) (by decide +kernel)

theorem row5VI1_a8 : row5VI1.ang 8 = arccos (((1 / 2 : ℚ) : ℝ) / √((1 / 2 : ℚ) : ℝ)) :=
  row5VI1.ang_nf 8 (1 / 2) (1 / 2) (by decide +kernel)

theorem row5VI1_f0 : row5VI1.ang 0 = π / 3 := by
  rw [row5VI1_a0] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5VI1_f1 : row5VI1.ang 1 = 3 * π / 4 := by
  rw [row5VI1_a1] <;> exact arccos_three_pi_div_four_of (by decide +kernel)

theorem row5VI1_f2 : row5VI1.ang 2 = π / 3 := by
  rw [row5VI1_a2] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5VI1_f4 : row5VI1.ang 4 = π / 2 := by
  rw [row5VI1_a4] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5VI1_f5 : row5VI1.ang 5 = π - row5VI1.ang 3 := by
  rw [row5VI1_a5, row5VI1_a3] <;> exact arccos_supp_of (by decide +kernel)

theorem row5VI1_f6 : row5VI1.ang 6 = π / 2 := by
  rw [row5VI1_a6] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5VI1_f7 : row5VI1.ang 7 = π / 4 := by
  rw [row5VI1_a7] <;> exact arccos_pi_div_four_of (by decide +kernel)

theorem row5VI1_f8 : row5VI1.ang 8 = π / 4 := by
  rw [row5VI1_a8] <;> exact arccos_pi_div_four_of (by decide +kernel)

theorem row5VI1_cL0 : row5VI1.holds (true, 0) := by
  show row5VI1.len 0 = (((1 / 2 : ℚ) : ℝ) * √((3 : ℚ) : ℝ))
  rw [row5VI1_l0] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VI1_cL1 : row5VI1.holds (true, 1) := by
  show row5VI1.len 1 = ((1 : ℚ) : ℝ)
  rw [row5VI1_l1] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VI1_cL2 : row5VI1.holds (true, 2) := by
  show row5VI1.len 2 = (((1 / 2 : ℚ) : ℝ) * √((3 : ℚ) : ℝ))
  rw [row5VI1_l2] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VI1_nL3 : ¬ row5VI1.holds (true, 3) := by
  show row5VI1.len 3 ≠ (((1 / 2 : ℚ) : ℝ) * √((3 : ℚ) : ℝ))
  rw [row5VI1_l3]
  push_cast
  apply ne_of_sq_ne (by positivity) (by positivity)
  norm_num [mul_pow, div_pow]

theorem row5VI1_nL4 : ¬ row5VI1.holds (true, 4) := by
  show row5VI1.len 4 ≠ ((1 : ℚ) : ℝ)
  rw [row5VI1_l4]
  push_cast
  apply ne_of_sq_ne (by positivity) (by positivity)
  norm_num [mul_pow, div_pow]

theorem row5VI1_nL5 : ¬ row5VI1.holds (true, 5) := by
  show row5VI1.len 5 ≠ (((1 / 2 : ℚ) : ℝ) * √((2 : ℚ) : ℝ))
  rw [row5VI1_l5]
  push_cast
  apply ne_of_sq_ne (by positivity) (by positivity)
  norm_num [mul_pow, div_pow]

theorem row5VI1_cL6 : row5VI1.holds (true, 6) := by
  show row5VI1.len 6 = ((1 : ℚ) : ℝ)
  rw [row5VI1_l6] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VI1_cL7 : row5VI1.holds (true, 7) := by
  show row5VI1.len 7 = (((1 / 2 : ℚ) : ℝ) + (row5VI1.len 7 - ((1 / 2 : ℚ) : ℝ)))
  rw [row5VI1_l7] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VI1_cL8 : row5VI1.holds (true, 8) := by
  show row5VI1.len 8 = (((1 / 2 : ℚ) : ℝ) - (row5VI1.len 7 - ((1 / 2 : ℚ) : ℝ)))
  rw [row5VI1_l7, row5VI1_l8] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VI1_cA0 : row5VI1.holds (false, 0) := by
  show row5VI1.ang 0 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VI1_f0, row5VI1_f1, row5VI1_f2, row5VI1_f4, row5VI1_f5, row5VI1_f6, row5VI1_f7, row5VI1_f8]

theorem row5VI1_cA1 : row5VI1.holds (false, 1) := by
  show row5VI1.ang 1 = ((3 / 4 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VI1_f0, row5VI1_f1, row5VI1_f2, row5VI1_f4, row5VI1_f5, row5VI1_f6, row5VI1_f7, row5VI1_f8]

theorem row5VI1_cA2 : row5VI1.holds (false, 2) := by
  show row5VI1.ang 2 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VI1_f0, row5VI1_f1, row5VI1_f2, row5VI1_f4, row5VI1_f5, row5VI1_f6, row5VI1_f7, row5VI1_f8]

theorem row5VI1_cA3 : row5VI1.holds (false, 3) := by
  show row5VI1.ang 3 = (((1 / 2 : ℚ) : ℝ) * π - (((1 / 2 : ℚ) : ℝ) * π - row5VI1.ang 3))
  (try push_cast)
  linarith [row5VI1_f0, row5VI1_f1, row5VI1_f2, row5VI1_f4, row5VI1_f5, row5VI1_f6, row5VI1_f7, row5VI1_f8]

theorem row5VI1_cA4 : row5VI1.holds (false, 4) := by
  show row5VI1.ang 4 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VI1_f0, row5VI1_f1, row5VI1_f2, row5VI1_f4, row5VI1_f5, row5VI1_f6, row5VI1_f7, row5VI1_f8]

theorem row5VI1_cA5 : row5VI1.holds (false, 5) := by
  show row5VI1.ang 5 = (((1 / 2 : ℚ) : ℝ) * π + (((1 / 2 : ℚ) : ℝ) * π - row5VI1.ang 3))
  (try push_cast)
  linarith [row5VI1_f0, row5VI1_f1, row5VI1_f2, row5VI1_f4, row5VI1_f5, row5VI1_f6, row5VI1_f7, row5VI1_f8]

theorem row5VI1_cA6 : row5VI1.holds (false, 6) := by
  show row5VI1.ang 6 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VI1_f0, row5VI1_f1, row5VI1_f2, row5VI1_f4, row5VI1_f5, row5VI1_f6, row5VI1_f7, row5VI1_f8]

theorem row5VI1_cA7 : row5VI1.holds (false, 7) := by
  show row5VI1.ang 7 = ((1 / 4 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VI1_f0, row5VI1_f1, row5VI1_f2, row5VI1_f4, row5VI1_f5, row5VI1_f6, row5VI1_f7, row5VI1_f8]

theorem row5VI1_cA8 : row5VI1.holds (false, 8) := by
  show row5VI1.ang 8 = ((1 / 4 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VI1_f0, row5VI1_f1, row5VI1_f2, row5VI1_f4, row5VI1_f5, row5VI1_f6, row5VI1_f7, row5VI1_f8]

theorem row5VI1_cells : ∀ c ∈ row5VI1.cells, (row5VI1.holds c ↔ (row5VI1.sym, c) ∉ goldbergDisagreements) := by
  intro c hc
  rw [show row5VI1.cells = [(true, 0), (true, 1), (true, 2), (true, 3), (true, 4), (true, 5), (true, 6), (true, 7), (true, 8), (false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 5), (false, 6), (false, 7), (false, 8)] by decide] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true row5VI1_cL0 (by decide)
  · exact iff_of_true row5VI1_cL1 (by decide)
  · exact iff_of_true row5VI1_cL2 (by decide)
  · exact iff_of_false row5VI1_nL3 (by decide)
  · exact iff_of_false row5VI1_nL4 (by decide)
  · exact iff_of_false row5VI1_nL5 (by decide)
  · exact iff_of_true row5VI1_cL6 (by decide)
  · exact iff_of_true row5VI1_cL7 (by decide)
  · exact iff_of_true row5VI1_cL8 (by decide)
  · exact iff_of_true row5VI1_cA0 (by decide)
  · exact iff_of_true row5VI1_cA1 (by decide)
  · exact iff_of_true row5VI1_cA2 (by decide)
  · exact iff_of_true row5VI1_cA3 (by decide)
  · exact iff_of_true row5VI1_cA4 (by decide)
  · exact iff_of_true row5VI1_cA5 (by decide)
  · exact iff_of_true row5VI1_cA6 (by decide)
  · exact iff_of_true row5VI1_cA7 (by decide)
  · exact iff_of_true row5VI1_cA8 (by decide)

theorem row5VI1_sum : row5VI1.angleSum = row5VI1.trueSum.eval row5VI1.adefs row5VI1.ang := by
  show row5VI1.ang 0 + (row5VI1.ang 1 + (row5VI1.ang 2 + (row5VI1.ang 3 + (row5VI1.ang 4 + (row5VI1.ang 5 + (row5VI1.ang 6 + (row5VI1.ang 7 + (row5VI1.ang 8 + (0))))))))) = ((47 / 12 : ℚ) : ℝ) * π
  push_cast
  linarith [row5VI1_f0, row5VI1_f1, row5VI1_f2, row5VI1_f4, row5VI1_f5, row5VI1_f6, row5VI1_f7, row5VI1_f8]

theorem row5VI1_psum : (row5VI1.angleSum = row5VI1.printedSum.eval row5VI1.adefs row5VI1.ang ↔ row5VI1.sym ≠ "5-VIII-0") := by
  refine iff_of_true ?_ (by decide)
  show row5VI1.ang 0 + (row5VI1.ang 1 + (row5VI1.ang 2 + (row5VI1.ang 3 + (row5VI1.ang 4 + (row5VI1.ang 5 + (row5VI1.ang 6 + (row5VI1.ang 7 + (row5VI1.ang 8 + (0))))))))) = ((47 / 12 : ℚ) : ℝ) * π
  push_cast
  linarith [row5VI1_f0, row5VI1_f1, row5VI1_f2, row5VI1_f4, row5VI1_f5, row5VI1_f6, row5VI1_f7, row5VI1_f8]

theorem row5VI1_rowsum : (row5VI1.rowSum = row5VI1.printedSum.eval row5VI1.adefs row5VI1.ang ↔ row5VI1.sym ∉ ["5-I", "5-VIII-0"]) := by
  refine iff_of_true ?_ (by decide)
  show ((1 / 3 : ℚ) : ℝ) * π + (((3 / 4 : ℚ) : ℝ) * π + (((1 / 3 : ℚ) : ℝ) * π + ((((1 / 2 : ℚ) : ℝ) * π - (((1 / 2 : ℚ) : ℝ) * π - row5VI1.ang 3)) + (((1 / 2 : ℚ) : ℝ) * π + ((((1 / 2 : ℚ) : ℝ) * π + (((1 / 2 : ℚ) : ℝ) * π - row5VI1.ang 3)) + (((1 / 2 : ℚ) : ℝ) * π + (((1 / 4 : ℚ) : ℝ) * π + (((1 / 4 : ℚ) : ℝ) * π + (0))))))))) = ((47 / 12 : ℚ) : ℝ) * π
  push_cast
  linarith [row5VI1_f0, row5VI1_f1, row5VI1_f2, row5VI1_f4, row5VI1_f5, row5VI1_f6, row5VI1_f7, row5VI1_f8]

theorem row5VI1_link : convexHull ℝ row5VI1.cornerSet = row5VI1.piece := by
  have h0 : framePt false ![(-1), 0, 0] = !₂[-1, 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h1 : framePt false ![(-1 / 2), (1 / 2), (1 / 2)] = !₂[-1 / 2, 1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h2 : framePt false ![(-1 / 2), (-1 / 2), (1 / 2)] = !₂[-1 / 2, -1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h3 : framePt false ![0, 0, 0] = !₂[0, 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h4 : framePt false ![(1 / 6), (1 / 2), (1 / 2)] = !₂[(1 / 3) / 2, 1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h5 : framePt false ![(-1 / 6), (-1 / 2), (1 / 2)] = !₂[-((1 / 3) / 2), -1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  show convexHull ℝ {z | ∃ v ∈ [![(-1), 0, 0], ![(-1 / 2), (1 / 2), (1 / 2)], ![(-1 / 2), (-1 / 2), (1 / 2)], ![0, 0, 0], ![(1 / 6), (1 / 2), (1 / 2)], ![(-1 / 6), (-1 / 2), (1 / 2)]], z = framePt false v} = goldberg5VI1 (1 / 3)
  unfold goldberg5VI1
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, h0, h1, h2, h3, h4, h5]
  all_goals tauto

theorem row5VI1_edges : ∀ e < row5VI1.angs.length, row5VI1.isEdge e = true → IsEdgeOf (convexHull ℝ row5VI1.cornerSet)
    (row5VI1.pt (row5VI1.edge e).1) (row5VI1.pt (row5VI1.edge e).2.1) (row5VI1.pt (row5VI1.edge e).2.2.1) (row5VI1.pt (row5VI1.edge e).2.2.2) := by
  intro e hlt he
  have hl : row5VI1.angs.length = 9 := rfl
  rw [hl] at hlt
  interval_cases e
  · exact row5VI1.isEdgeOf_of 0 (by decide +kernel)
  · exact row5VI1.isEdgeOf_of 1 (by decide +kernel)
  · exact row5VI1.isEdgeOf_of 2 (by decide +kernel)
  · exact row5VI1.isEdgeOf_of 3 (by decide +kernel)
  · exact row5VI1.isEdgeOf_of 4 (by decide +kernel)
  · exact row5VI1.isEdgeOf_of 5 (by decide +kernel)
  · exact row5VI1.isEdgeOf_of 6 (by decide +kernel)
  · exact row5VI1.isEdgeOf_of 7 (by decide +kernel)
  · exact row5VI1.isEdgeOf_of 8 (by decide +kernel)

/-! ### 5-VI-0 -/


theorem row5VI0_l0 : row5VI0.len 0 = ((1 / 2 : ℚ) : ℝ) * √((3 : ℚ) : ℝ) := row5VI0.len_nf 0 (1 / 2) 3 (by decide +kernel)

theorem row5VI0_l1 : row5VI0.len 1 = ((1 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VI0.len_nf 1 1 1 (by decide +kernel)

theorem row5VI0_l2 : row5VI0.len 2 = ((1 / 2 : ℚ) : ℝ) * √((3 : ℚ) : ℝ) := row5VI0.len_nf 2 (1 / 2) 3 (by decide +kernel)

theorem row5VI0_l3 : row5VI0.len 3 = ((1 / 2 : ℚ) : ℝ) * √((3 : ℚ) : ℝ) := row5VI0.len_nf 3 (1 / 2) 3 (by decide +kernel)

theorem row5VI0_l4 : row5VI0.len 4 = ((1 : ℚ) : ℝ) * √((2 : ℚ) : ℝ) := row5VI0.len_nf 4 1 2 (by decide +kernel)

theorem row5VI0_l5 : row5VI0.len 5 = ((1 / 2 : ℚ) : ℝ) * √((3 : ℚ) : ℝ) := row5VI0.len_nf 5 (1 / 2) 3 (by decide +kernel)

theorem row5VI0_l6 : row5VI0.len 6 = ((1 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VI0.len_nf 6 1 1 (by decide +kernel)

theorem row5VI0_l7 : row5VI0.len 7 = ((1 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VI0.len_nf 7 1 1 (by decide +kernel)

theorem row5VI0_a0 : row5VI0.ang 0 = arccos (((1 / 3 : ℚ) : ℝ) / √((4 / 9 : ℚ) : ℝ)) :=
  row5VI0.ang_nf 0 (1 / 3) (4 / 9) (by decide +kernel)

theorem row5VI0_a1 : row5VI0.ang 1 = arccos (((-1 / 2 : ℚ) : ℝ) / √((1 / 2 : ℚ) : ℝ)) :=
  row5VI0.ang_nf 1 (-1 / 2) (1 / 2) (by decide +kernel)

theorem row5VI0_a2 : row5VI0.ang 2 = arccos (((1 / 3 : ℚ) : ℝ) / √((4 / 9 : ℚ) : ℝ)) :=
  row5VI0.ang_nf 2 (1 / 3) (4 / 9) (by decide +kernel)

theorem row5VI0_a3 : row5VI0.ang 3 = arccos (((1 / 3 : ℚ) : ℝ) / √((4 / 9 : ℚ) : ℝ)) :=
  row5VI0.ang_nf 3 (1 / 3) (4 / 9) (by decide +kernel)

theorem row5VI0_a4 : row5VI0.ang 4 = arccos (((0 : ℚ) : ℝ) / √((1 / 8 : ℚ) : ℝ)) :=
  row5VI0.ang_nf 4 0 (1 / 8) (by decide +kernel)

theorem row5VI0_a5 : row5VI0.ang 5 = arccos (((-1 / 3 : ℚ) : ℝ) / √((4 / 9 : ℚ) : ℝ)) :=
  row5VI0.ang_nf 5 (-1 / 3) (4 / 9) (by decide +kernel)

theorem row5VI0_a6 : row5VI0.ang 6 = arccos (((0 : ℚ) : ℝ) / √((1 / 4 : ℚ) : ℝ)) :=
  row5VI0.ang_nf 6 0 (1 / 4) (by decide +kernel)

theorem row5VI0_a7 : row5VI0.ang 7 = arccos (((1 / 2 : ℚ) : ℝ) / √((1 / 2 : ℚ) : ℝ)) :=
  row5VI0.ang_nf 7 (1 / 2) (1 / 2) (by decide +kernel)

theorem row5VI0_f0 : row5VI0.ang 0 = π / 3 := by
  rw [row5VI0_a0] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5VI0_f1 : row5VI0.ang 1 = 3 * π / 4 := by
  rw [row5VI0_a1] <;> exact arccos_three_pi_div_four_of (by decide +kernel)

theorem row5VI0_f2 : row5VI0.ang 2 = π / 3 := by
  rw [row5VI0_a2] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5VI0_f3 : row5VI0.ang 3 = π / 3 := by
  rw [row5VI0_a3] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5VI0_f4 : row5VI0.ang 4 = π / 2 := by
  rw [row5VI0_a4] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5VI0_f5 : row5VI0.ang 5 = 2 * π / 3 := by
  rw [row5VI0_a5] <;> exact arccos_two_pi_div_three_of (by decide +kernel)

theorem row5VI0_f6 : row5VI0.ang 6 = π / 2 := by
  rw [row5VI0_a6] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5VI0_f7 : row5VI0.ang 7 = π / 4 := by
  rw [row5VI0_a7] <;> exact arccos_pi_div_four_of (by decide +kernel)

theorem row5VI0_nL0 : ¬ row5VI0.holds (true, 0) := by
  show row5VI0.len 0 ≠ ((3 / 2 : ℚ) : ℝ)
  rw [row5VI0_l0]
  push_cast
  apply ne_of_sq_ne (by positivity) (by positivity)
  norm_num [mul_pow, div_pow]

theorem row5VI0_cL1 : row5VI0.holds (true, 1) := by
  show row5VI0.len 1 = ((1 : ℚ) : ℝ)
  rw [row5VI0_l1] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VI0_nL2 : ¬ row5VI0.holds (true, 2) := by
  show row5VI0.len 2 ≠ ((3 / 2 : ℚ) : ℝ)
  rw [row5VI0_l2]
  push_cast
  apply ne_of_sq_ne (by positivity) (by positivity)
  norm_num [mul_pow, div_pow]

theorem row5VI0_nL3 : ¬ row5VI0.holds (true, 3) := by
  show row5VI0.len 3 ≠ ((3 : ℚ) : ℝ)
  rw [row5VI0_l3]
  push_cast
  apply ne_of_sq_ne (by positivity) (by positivity)
  norm_num [mul_pow, div_pow]

theorem row5VI0_nL4 : ¬ row5VI0.holds (true, 4) := by
  show row5VI0.len 4 ≠ ((2 : ℚ) : ℝ)
  rw [row5VI0_l4]
  push_cast
  apply ne_of_sq_ne (by positivity) (by positivity)
  norm_num [mul_pow, div_pow]

theorem row5VI0_nL5 : ¬ row5VI0.holds (true, 5) := by
  show row5VI0.len 5 ≠ ((3 : ℚ) : ℝ)
  rw [row5VI0_l5]
  push_cast
  apply ne_of_sq_ne (by positivity) (by positivity)
  norm_num [mul_pow, div_pow]

theorem row5VI0_cL6 : row5VI0.holds (true, 6) := by
  show row5VI0.len 6 = ((1 : ℚ) : ℝ)
  rw [row5VI0_l6] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VI0_cL7 : row5VI0.holds (true, 7) := by
  show row5VI0.len 7 = ((1 : ℚ) : ℝ)
  rw [row5VI0_l7] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VI0_cL8 : row5VI0.holds (true, 8) := by
  show row5VI0.len 8 = ((0 : ℚ) : ℝ)
  rw [row5VI0.len_eq, show row5VI0.lenQ 8 = 0 by decide +kernel]; push_cast; simp

theorem row5VI0_cA0 : row5VI0.holds (false, 0) := by
  show row5VI0.ang 0 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VI0_f0, row5VI0_f1, row5VI0_f2, row5VI0_f3, row5VI0_f4, row5VI0_f5, row5VI0_f6, row5VI0_f7]

theorem row5VI0_cA1 : row5VI0.holds (false, 1) := by
  show row5VI0.ang 1 = ((3 / 4 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VI0_f0, row5VI0_f1, row5VI0_f2, row5VI0_f3, row5VI0_f4, row5VI0_f5, row5VI0_f6, row5VI0_f7]

theorem row5VI0_cA2 : row5VI0.holds (false, 2) := by
  show row5VI0.ang 2 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VI0_f0, row5VI0_f1, row5VI0_f2, row5VI0_f3, row5VI0_f4, row5VI0_f5, row5VI0_f6, row5VI0_f7]

theorem row5VI0_cA3 : row5VI0.holds (false, 3) := by
  show row5VI0.ang 3 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VI0_f0, row5VI0_f1, row5VI0_f2, row5VI0_f3, row5VI0_f4, row5VI0_f5, row5VI0_f6, row5VI0_f7]

theorem row5VI0_cA4 : row5VI0.holds (false, 4) := by
  show row5VI0.ang 4 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VI0_f0, row5VI0_f1, row5VI0_f2, row5VI0_f3, row5VI0_f4, row5VI0_f5, row5VI0_f6, row5VI0_f7]

theorem row5VI0_cA5 : row5VI0.holds (false, 5) := by
  show row5VI0.ang 5 = ((2 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VI0_f0, row5VI0_f1, row5VI0_f2, row5VI0_f3, row5VI0_f4, row5VI0_f5, row5VI0_f6, row5VI0_f7]

theorem row5VI0_cA6 : row5VI0.holds (false, 6) := by
  show row5VI0.ang 6 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VI0_f0, row5VI0_f1, row5VI0_f2, row5VI0_f3, row5VI0_f4, row5VI0_f5, row5VI0_f6, row5VI0_f7]

theorem row5VI0_cA7 : row5VI0.holds (false, 7) := by
  show row5VI0.ang 7 = ((1 / 4 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VI0_f0, row5VI0_f1, row5VI0_f2, row5VI0_f3, row5VI0_f4, row5VI0_f5, row5VI0_f6, row5VI0_f7]

theorem row5VI0_cA8 : row5VI0.holds (false, 8) := rfl

theorem row5VI0_cells : ∀ c ∈ row5VI0.cells, (row5VI0.holds c ↔ (row5VI0.sym, c) ∉ goldbergDisagreements) := by
  intro c hc
  rw [show row5VI0.cells = [(true, 0), (true, 1), (true, 2), (true, 3), (true, 4), (true, 5), (true, 6), (true, 7), (true, 8), (false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 5), (false, 6), (false, 7), (false, 8)] by decide] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false row5VI0_nL0 (by decide)
  · exact iff_of_true row5VI0_cL1 (by decide)
  · exact iff_of_false row5VI0_nL2 (by decide)
  · exact iff_of_false row5VI0_nL3 (by decide)
  · exact iff_of_false row5VI0_nL4 (by decide)
  · exact iff_of_false row5VI0_nL5 (by decide)
  · exact iff_of_true row5VI0_cL6 (by decide)
  · exact iff_of_true row5VI0_cL7 (by decide)
  · exact iff_of_true row5VI0_cL8 (by decide)
  · exact iff_of_true row5VI0_cA0 (by decide)
  · exact iff_of_true row5VI0_cA1 (by decide)
  · exact iff_of_true row5VI0_cA2 (by decide)
  · exact iff_of_true row5VI0_cA3 (by decide)
  · exact iff_of_true row5VI0_cA4 (by decide)
  · exact iff_of_true row5VI0_cA5 (by decide)
  · exact iff_of_true row5VI0_cA6 (by decide)
  · exact iff_of_true row5VI0_cA7 (by decide)
  · exact iff_of_true row5VI0_cA8 (by decide)

theorem row5VI0_sum : row5VI0.angleSum = row5VI0.trueSum.eval row5VI0.adefs row5VI0.ang := by
  show row5VI0.ang 0 + (row5VI0.ang 1 + (row5VI0.ang 2 + (row5VI0.ang 3 + (row5VI0.ang 4 + (row5VI0.ang 5 + (row5VI0.ang 6 + (row5VI0.ang 7 + (0)))))))) = ((11 / 3 : ℚ) : ℝ) * π
  push_cast
  linarith [row5VI0_f0, row5VI0_f1, row5VI0_f2, row5VI0_f3, row5VI0_f4, row5VI0_f5, row5VI0_f6, row5VI0_f7]

theorem row5VI0_psum : (row5VI0.angleSum = row5VI0.printedSum.eval row5VI0.adefs row5VI0.ang ↔ row5VI0.sym ≠ "5-VIII-0") := by
  refine iff_of_true ?_ (by decide)
  show row5VI0.ang 0 + (row5VI0.ang 1 + (row5VI0.ang 2 + (row5VI0.ang 3 + (row5VI0.ang 4 + (row5VI0.ang 5 + (row5VI0.ang 6 + (row5VI0.ang 7 + (0)))))))) = ((11 / 3 : ℚ) : ℝ) * π
  push_cast
  linarith [row5VI0_f0, row5VI0_f1, row5VI0_f2, row5VI0_f3, row5VI0_f4, row5VI0_f5, row5VI0_f6, row5VI0_f7]

theorem row5VI0_rowsum : (row5VI0.rowSum = row5VI0.printedSum.eval row5VI0.adefs row5VI0.ang ↔ row5VI0.sym ∉ ["5-I", "5-VIII-0"]) := by
  refine iff_of_true ?_ (by decide)
  show ((1 / 3 : ℚ) : ℝ) * π + (((3 / 4 : ℚ) : ℝ) * π + (((1 / 3 : ℚ) : ℝ) * π + (((1 / 3 : ℚ) : ℝ) * π + (((1 / 2 : ℚ) : ℝ) * π + (((2 / 3 : ℚ) : ℝ) * π + (((1 / 2 : ℚ) : ℝ) * π + (((1 / 4 : ℚ) : ℝ) * π + (0 + (0))))))))) = ((11 / 3 : ℚ) : ℝ) * π
  push_cast
  linarith [row5VI0_f0, row5VI0_f1, row5VI0_f2, row5VI0_f3, row5VI0_f4, row5VI0_f5, row5VI0_f6, row5VI0_f7]

theorem row5VI0_link : convexHull ℝ row5VI0.cornerSet = row5VI0.piece := by
  have h0 : framePt false ![(-1), 0, 0] = !₂[-1, 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h1 : framePt false ![(-1 / 2), (1 / 2), (1 / 2)] = !₂[-1 / 2, 1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h2 : framePt false ![(-1 / 2), (-1 / 2), (1 / 2)] = !₂[-1 / 2, -1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h3 : framePt false ![0, 0, 0] = !₂[0, 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h4 : framePt false ![(1 / 2), (1 / 2), (1 / 2)] = !₂[1 / 2, 1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h5 : framePt false ![(-1 / 2), (-1 / 2), (1 / 2)] = !₂[-1 / 2, -1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  show convexHull ℝ {z | ∃ v ∈ [![(-1), 0, 0], ![(-1 / 2), (1 / 2), (1 / 2)], ![(-1 / 2), (-1 / 2), (1 / 2)], ![0, 0, 0], ![(1 / 2), (1 / 2), (1 / 2)], ![(-1 / 2), (-1 / 2), (1 / 2)]], z = framePt false v} = goldberg5VI0
  unfold goldberg5VI0
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, h0, h1, h2, h3, h4, h5]
  all_goals tauto

theorem row5VI0_edges : ∀ e < row5VI0.angs.length, row5VI0.isEdge e = true → IsEdgeOf (convexHull ℝ row5VI0.cornerSet)
    (row5VI0.pt (row5VI0.edge e).1) (row5VI0.pt (row5VI0.edge e).2.1) (row5VI0.pt (row5VI0.edge e).2.2.1) (row5VI0.pt (row5VI0.edge e).2.2.2) := by
  intro e hlt he
  have hl : row5VI0.angs.length = 9 := rfl
  rw [hl] at hlt
  interval_cases e
  · exact row5VI0.isEdgeOf_of 0 (by decide +kernel)
  · exact row5VI0.isEdgeOf_of 1 (by decide +kernel)
  · exact row5VI0.isEdgeOf_of 2 (by decide +kernel)
  · exact row5VI0.isEdgeOf_of 3 (by decide +kernel)
  · exact row5VI0.isEdgeOf_of 4 (by decide +kernel)
  · exact row5VI0.isEdgeOf_of 5 (by decide +kernel)
  · exact row5VI0.isEdgeOf_of 6 (by decide +kernel)
  · exact row5VI0.isEdgeOf_of 7 (by decide +kernel)
  · exact absurd he (by decide)

/-! ### 5-VII -/


theorem row5VII_l0 : row5VII.len 0 = ((1 / 2 : ℚ) : ℝ) * √((2 : ℚ) : ℝ) := row5VII.len_nf 0 (1 / 2) 2 (by decide +kernel)

theorem row5VII_l1 : row5VII.len 1 = ((1 / 2 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VII.len_nf 1 (1 / 2) 1 (by decide +kernel)

theorem row5VII_l2 : row5VII.len 2 = ((1 / 2 : ℚ) : ℝ) * √((3 : ℚ) : ℝ) := row5VII.len_nf 2 (1 / 2) 3 (by decide +kernel)

theorem row5VII_l3 : row5VII.len 3 = ((1 / 2 : ℚ) : ℝ) * √((2 : ℚ) : ℝ) := row5VII.len_nf 3 (1 / 2) 2 (by decide +kernel)

theorem row5VII_l4 : row5VII.len 4 = ((1 / 2 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VII.len_nf 4 (1 / 2) 1 (by decide +kernel)

theorem row5VII_l5 : row5VII.len 5 = ((1 / 2 : ℚ) : ℝ) * √((3 : ℚ) : ℝ) := row5VII.len_nf 5 (1 / 2) 3 (by decide +kernel)

theorem row5VII_l6 : row5VII.len 6 = ((2 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VII.len_nf 6 2 1 (by decide +kernel)

theorem row5VII_l7 : row5VII.len 7 = ((1 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VII.len_nf 7 1 1 (by decide +kernel)

theorem row5VII_l8 : row5VII.len 8 = ((1 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VII.len_nf 8 1 1 (by decide +kernel)

theorem row5VII_a0 : row5VII.ang 0 = arccos (((0 : ℚ) : ℝ) / √((1 / 2 : ℚ) : ℝ)) :=
  row5VII.ang_nf 0 0 (1 / 2) (by decide +kernel)

theorem row5VII_a1 : row5VII.ang 1 = arccos (((-1 / 2 : ℚ) : ℝ) / √((1 / 2 : ℚ) : ℝ)) :=
  row5VII.ang_nf 1 (-1 / 2) (1 / 2) (by decide +kernel)

theorem row5VII_a2 : row5VII.ang 2 = arccos (((1 / 3 : ℚ) : ℝ) / √((4 / 9 : ℚ) : ℝ)) :=
  row5VII.ang_nf 2 (1 / 3) (4 / 9) (by decide +kernel)

theorem row5VII_a3 : row5VII.ang 3 = arccos (((0 : ℚ) : ℝ) / √((1 / 2 : ℚ) : ℝ)) :=
  row5VII.ang_nf 3 0 (1 / 2) (by decide +kernel)

theorem row5VII_a4 : row5VII.ang 4 = arccos (((-1 / 2 : ℚ) : ℝ) / √((1 / 2 : ℚ) : ℝ)) :=
  row5VII.ang_nf 4 (-1 / 2) (1 / 2) (by decide +kernel)

theorem row5VII_a5 : row5VII.ang 5 = arccos (((1 / 3 : ℚ) : ℝ) / √((4 / 9 : ℚ) : ℝ)) :=
  row5VII.ang_nf 5 (1 / 3) (4 / 9) (by decide +kernel)

theorem row5VII_a6 : row5VII.ang 6 = arccos (((1 / 4 : ℚ) : ℝ) / √((1 / 8 : ℚ) : ℝ)) :=
  row5VII.ang_nf 6 (1 / 4) (1 / 8) (by decide +kernel)

theorem row5VII_a7 : row5VII.ang 7 = arccos (((0 : ℚ) : ℝ) / √((1 / 16 : ℚ) : ℝ)) :=
  row5VII.ang_nf 7 0 (1 / 16) (by decide +kernel)

theorem row5VII_a8 : row5VII.ang 8 = arccos (((1 / 4 : ℚ) : ℝ) / √((1 / 8 : ℚ) : ℝ)) :=
  row5VII.ang_nf 8 (1 / 4) (1 / 8) (by decide +kernel)

theorem row5VII_f0 : row5VII.ang 0 = π / 2 := by
  rw [row5VII_a0] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5VII_f1 : row5VII.ang 1 = 3 * π / 4 := by
  rw [row5VII_a1] <;> exact arccos_three_pi_div_four_of (by decide +kernel)

theorem row5VII_f2 : row5VII.ang 2 = π / 3 := by
  rw [row5VII_a2] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5VII_f3 : row5VII.ang 3 = π / 2 := by
  rw [row5VII_a3] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5VII_f4 : row5VII.ang 4 = 3 * π / 4 := by
  rw [row5VII_a4] <;> exact arccos_three_pi_div_four_of (by decide +kernel)

theorem row5VII_f5 : row5VII.ang 5 = π / 3 := by
  rw [row5VII_a5] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5VII_f6 : row5VII.ang 6 = π / 4 := by
  rw [row5VII_a6] <;> exact arccos_pi_div_four_of (by decide +kernel)

theorem row5VII_f7 : row5VII.ang 7 = π / 2 := by
  rw [row5VII_a7] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5VII_f8 : row5VII.ang 8 = π / 4 := by
  rw [row5VII_a8] <;> exact arccos_pi_div_four_of (by decide +kernel)

theorem row5VII_cL0 : row5VII.holds (true, 0) := by
  show row5VII.len 0 = (((1 / 2 : ℚ) : ℝ) * √((2 : ℚ) : ℝ))
  rw [row5VII_l0] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VII_cL1 : row5VII.holds (true, 1) := by
  show row5VII.len 1 = ((1 / 2 : ℚ) : ℝ)
  rw [row5VII_l1] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VII_cL2 : row5VII.holds (true, 2) := by
  show row5VII.len 2 = (((1 / 2 : ℚ) : ℝ) * √((3 : ℚ) : ℝ))
  rw [row5VII_l2] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VII_cL3 : row5VII.holds (true, 3) := by
  show row5VII.len 3 = (((1 / 2 : ℚ) : ℝ) * √((2 : ℚ) : ℝ))
  rw [row5VII_l3] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VII_cL4 : row5VII.holds (true, 4) := by
  show row5VII.len 4 = ((1 / 2 : ℚ) : ℝ)
  rw [row5VII_l4] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VII_cL5 : row5VII.holds (true, 5) := by
  show row5VII.len 5 = (((1 / 2 : ℚ) : ℝ) * √((3 : ℚ) : ℝ))
  rw [row5VII_l5] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VII_cL6 : row5VII.holds (true, 6) := by
  show row5VII.len 6 = ((2 : ℚ) : ℝ)
  rw [row5VII_l6] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VII_cL7 : row5VII.holds (true, 7) := by
  show row5VII.len 7 = ((1 : ℚ) : ℝ)
  rw [row5VII_l7] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VII_cL8 : row5VII.holds (true, 8) := by
  show row5VII.len 8 = ((1 : ℚ) : ℝ)
  rw [row5VII_l8] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VII_cA0 : row5VII.holds (false, 0) := by
  show row5VII.ang 0 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VII_f0, row5VII_f1, row5VII_f2, row5VII_f3, row5VII_f4, row5VII_f5, row5VII_f6, row5VII_f7, row5VII_f8]

theorem row5VII_cA1 : row5VII.holds (false, 1) := by
  show row5VII.ang 1 = ((3 / 4 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VII_f0, row5VII_f1, row5VII_f2, row5VII_f3, row5VII_f4, row5VII_f5, row5VII_f6, row5VII_f7, row5VII_f8]

theorem row5VII_cA2 : row5VII.holds (false, 2) := by
  show row5VII.ang 2 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VII_f0, row5VII_f1, row5VII_f2, row5VII_f3, row5VII_f4, row5VII_f5, row5VII_f6, row5VII_f7, row5VII_f8]

theorem row5VII_cA3 : row5VII.holds (false, 3) := by
  show row5VII.ang 3 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VII_f0, row5VII_f1, row5VII_f2, row5VII_f3, row5VII_f4, row5VII_f5, row5VII_f6, row5VII_f7, row5VII_f8]

theorem row5VII_cA4 : row5VII.holds (false, 4) := by
  show row5VII.ang 4 = ((3 / 4 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VII_f0, row5VII_f1, row5VII_f2, row5VII_f3, row5VII_f4, row5VII_f5, row5VII_f6, row5VII_f7, row5VII_f8]

theorem row5VII_cA5 : row5VII.holds (false, 5) := by
  show row5VII.ang 5 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VII_f0, row5VII_f1, row5VII_f2, row5VII_f3, row5VII_f4, row5VII_f5, row5VII_f6, row5VII_f7, row5VII_f8]

theorem row5VII_cA6 : row5VII.holds (false, 6) := by
  show row5VII.ang 6 = ((1 / 4 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VII_f0, row5VII_f1, row5VII_f2, row5VII_f3, row5VII_f4, row5VII_f5, row5VII_f6, row5VII_f7, row5VII_f8]

theorem row5VII_cA7 : row5VII.holds (false, 7) := by
  show row5VII.ang 7 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VII_f0, row5VII_f1, row5VII_f2, row5VII_f3, row5VII_f4, row5VII_f5, row5VII_f6, row5VII_f7, row5VII_f8]

theorem row5VII_cA8 : row5VII.holds (false, 8) := by
  show row5VII.ang 8 = ((1 / 4 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VII_f0, row5VII_f1, row5VII_f2, row5VII_f3, row5VII_f4, row5VII_f5, row5VII_f6, row5VII_f7, row5VII_f8]

theorem row5VII_cells : ∀ c ∈ row5VII.cells, (row5VII.holds c ↔ (row5VII.sym, c) ∉ goldbergDisagreements) := by
  intro c hc
  rw [show row5VII.cells = [(true, 0), (true, 1), (true, 2), (true, 3), (true, 4), (true, 5), (true, 6), (true, 7), (true, 8), (false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 5), (false, 6), (false, 7), (false, 8)] by decide] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true row5VII_cL0 (by decide)
  · exact iff_of_true row5VII_cL1 (by decide)
  · exact iff_of_true row5VII_cL2 (by decide)
  · exact iff_of_true row5VII_cL3 (by decide)
  · exact iff_of_true row5VII_cL4 (by decide)
  · exact iff_of_true row5VII_cL5 (by decide)
  · exact iff_of_true row5VII_cL6 (by decide)
  · exact iff_of_true row5VII_cL7 (by decide)
  · exact iff_of_true row5VII_cL8 (by decide)
  · exact iff_of_true row5VII_cA0 (by decide)
  · exact iff_of_true row5VII_cA1 (by decide)
  · exact iff_of_true row5VII_cA2 (by decide)
  · exact iff_of_true row5VII_cA3 (by decide)
  · exact iff_of_true row5VII_cA4 (by decide)
  · exact iff_of_true row5VII_cA5 (by decide)
  · exact iff_of_true row5VII_cA6 (by decide)
  · exact iff_of_true row5VII_cA7 (by decide)
  · exact iff_of_true row5VII_cA8 (by decide)

theorem row5VII_sum : row5VII.angleSum = row5VII.trueSum.eval row5VII.adefs row5VII.ang := by
  show row5VII.ang 0 + (row5VII.ang 1 + (row5VII.ang 2 + (row5VII.ang 3 + (row5VII.ang 4 + (row5VII.ang 5 + (row5VII.ang 6 + (row5VII.ang 7 + (row5VII.ang 8 + (0))))))))) = ((25 / 6 : ℚ) : ℝ) * π
  push_cast
  linarith [row5VII_f0, row5VII_f1, row5VII_f2, row5VII_f3, row5VII_f4, row5VII_f5, row5VII_f6, row5VII_f7, row5VII_f8]

theorem row5VII_psum : (row5VII.angleSum = row5VII.printedSum.eval row5VII.adefs row5VII.ang ↔ row5VII.sym ≠ "5-VIII-0") := by
  refine iff_of_true ?_ (by decide)
  show row5VII.ang 0 + (row5VII.ang 1 + (row5VII.ang 2 + (row5VII.ang 3 + (row5VII.ang 4 + (row5VII.ang 5 + (row5VII.ang 6 + (row5VII.ang 7 + (row5VII.ang 8 + (0))))))))) = ((25 / 6 : ℚ) : ℝ) * π
  push_cast
  linarith [row5VII_f0, row5VII_f1, row5VII_f2, row5VII_f3, row5VII_f4, row5VII_f5, row5VII_f6, row5VII_f7, row5VII_f8]

theorem row5VII_rowsum : (row5VII.rowSum = row5VII.printedSum.eval row5VII.adefs row5VII.ang ↔ row5VII.sym ∉ ["5-I", "5-VIII-0"]) := by
  refine iff_of_true ?_ (by decide)
  show ((1 / 2 : ℚ) : ℝ) * π + (((3 / 4 : ℚ) : ℝ) * π + (((1 / 3 : ℚ) : ℝ) * π + (((1 / 2 : ℚ) : ℝ) * π + (((3 / 4 : ℚ) : ℝ) * π + (((1 / 3 : ℚ) : ℝ) * π + (((1 / 4 : ℚ) : ℝ) * π + (((1 / 2 : ℚ) : ℝ) * π + (((1 / 4 : ℚ) : ℝ) * π + (0))))))))) = ((25 / 6 : ℚ) : ℝ) * π
  push_cast
  linarith [row5VII_f0, row5VII_f1, row5VII_f2, row5VII_f3, row5VII_f4, row5VII_f5, row5VII_f6, row5VII_f7, row5VII_f8]

theorem row5VII_link : convexHull ℝ row5VII.cornerSet = row5VII.piece := by
  have h0 : framePt false ![(-1), 0, 0] = !₂[-1, 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h1 : framePt false ![(-1 / 2), 0, (1 / 2)] = !₂[-1 / 2, 0, 1 / 2] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h2 : framePt false ![(-1 / 2), (1 / 2), (1 / 2)] = !₂[-1 / 2, 1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h3 : framePt false ![1, 0, 0] = !₂[1, 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h4 : framePt false ![(1 / 2), 0, (1 / 2)] = !₂[1 / 2, 0, 1 / 2] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h5 : framePt false ![(1 / 2), (1 / 2), (1 / 2)] = !₂[1 / 2, 1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  show convexHull ℝ {z | ∃ v ∈ [![(-1), 0, 0], ![(-1 / 2), 0, (1 / 2)], ![(-1 / 2), (1 / 2), (1 / 2)], ![1, 0, 0], ![(1 / 2), 0, (1 / 2)], ![(1 / 2), (1 / 2), (1 / 2)]], z = framePt false v} = goldberg5VII
  unfold goldberg5VII
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, h0, h1, h2, h3, h4, h5]
  all_goals tauto

theorem row5VII_edges : ∀ e < row5VII.angs.length, row5VII.isEdge e = true → IsEdgeOf (convexHull ℝ row5VII.cornerSet)
    (row5VII.pt (row5VII.edge e).1) (row5VII.pt (row5VII.edge e).2.1) (row5VII.pt (row5VII.edge e).2.2.1) (row5VII.pt (row5VII.edge e).2.2.2) := by
  intro e hlt he
  have hl : row5VII.angs.length = 9 := rfl
  rw [hl] at hlt
  interval_cases e
  · exact row5VII.isEdgeOf_of 0 (by decide +kernel)
  · exact row5VII.isEdgeOf_of 1 (by decide +kernel)
  · exact row5VII.isEdgeOf_of 2 (by decide +kernel)
  · exact row5VII.isEdgeOf_of 3 (by decide +kernel)
  · exact row5VII.isEdgeOf_of 4 (by decide +kernel)
  · exact row5VII.isEdgeOf_of 5 (by decide +kernel)
  · exact row5VII.isEdgeOf_of 6 (by decide +kernel)
  · exact row5VII.isEdgeOf_of 7 (by decide +kernel)
  · exact row5VII.isEdgeOf_of 8 (by decide +kernel)

/-! ### 5-VIII-1 -/


theorem row5VIII1_l0 : row5VIII1.len 0 = ((1 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VIII1.len_nf 0 1 1 (by decide +kernel)

theorem row5VIII1_l1 : row5VIII1.len 1 = ((3 / 2 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VIII1.len_nf 1 (3 / 2) 1 (by decide +kernel)

theorem row5VIII1_l2 : row5VIII1.len 2 = ((1 / 2 : ℚ) : ℝ) * √((5 : ℚ) : ℝ) := row5VIII1.len_nf 2 (1 / 2) 5 (by decide +kernel)

theorem row5VIII1_l3 : row5VIII1.len 3 = ((1 / 2 : ℚ) : ℝ) * √((5 : ℚ) : ℝ) := row5VIII1.len_nf 3 (1 / 2) 5 (by decide +kernel)

theorem row5VIII1_l4 : row5VIII1.len 4 = ((3 / 2 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VIII1.len_nf 4 (3 / 2) 1 (by decide +kernel)

theorem row5VIII1_l5 : row5VIII1.len 5 = ((1 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VIII1.len_nf 5 1 1 (by decide +kernel)

theorem row5VIII1_l6 : row5VIII1.len 6 = ((7 / 4 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VIII1.len_nf 6 (7 / 4) 1 (by decide +kernel)

theorem row5VIII1_l7 : row5VIII1.len 7 = ((9 / 4 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VIII1.len_nf 7 (9 / 4) 1 (by decide +kernel)

theorem row5VIII1_l8 : row5VIII1.len 8 = ((5 / 4 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VIII1.len_nf 8 (5 / 4) 1 (by decide +kernel)

theorem row5VIII1_a0 : row5VIII1.ang 0 = arccos (((7 / 8 : ℚ) : ℝ) / √((245 / 64 : ℚ) : ℝ)) :=
  row5VIII1.ang_nf 0 (7 / 8) (245 / 64) (by decide +kernel)

theorem row5VIII1_a1 : row5VIII1.ang 1 = arccos (((-1 / 2 : ℚ) : ℝ) / √((5 / 2 : ℚ) : ℝ)) :=
  row5VIII1.ang_nf 1 (-1 / 2) (5 / 2) (by decide +kernel)

theorem row5VIII1_a2 : row5VIII1.ang 2 = arccos (((0 : ℚ) : ℝ) / √((49 / 20 : ℚ) : ℝ)) :=
  row5VIII1.ang_nf 2 0 (49 / 20) (by decide +kernel)

theorem row5VIII1_a3 : row5VIII1.ang 3 = arccos (((0 : ℚ) : ℝ) / √((49 / 20 : ℚ) : ℝ)) :=
  row5VIII1.ang_nf 3 0 (49 / 20) (by decide +kernel)

theorem row5VIII1_a4 : row5VIII1.ang 4 = arccos (((1 / 2 : ℚ) : ℝ) / √((5 / 2 : ℚ) : ℝ)) :=
  row5VIII1.ang_nf 4 (1 / 2) (5 / 2) (by decide +kernel)

theorem row5VIII1_a5 : row5VIII1.ang 5 = arccos (((-7 / 8 : ℚ) : ℝ) / √((245 / 64 : ℚ) : ℝ)) :=
  row5VIII1.ang_nf 5 (-7 / 8) (245 / 64) (by decide +kernel)

theorem row5VIII1_a6 : row5VIII1.ang 6 = arccos (((0 : ℚ) : ℝ) / √((1 : ℚ) : ℝ)) :=
  row5VIII1.ang_nf 6 0 1 (by decide +kernel)

theorem row5VIII1_a7 : row5VIII1.ang 7 = arccos (((1 : ℚ) : ℝ) / √((2 : ℚ) : ℝ)) :=
  row5VIII1.ang_nf 7 1 2 (by decide +kernel)

theorem row5VIII1_a8 : row5VIII1.ang 8 = arccos (((1 : ℚ) : ℝ) / √((2 : ℚ) : ℝ)) :=
  row5VIII1.ang_nf 8 1 2 (by decide +kernel)

theorem row5VIII1_f2 : row5VIII1.ang 2 = π / 2 := by
  rw [row5VIII1_a2] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5VIII1_f3 : row5VIII1.ang 3 = π / 2 := by
  rw [row5VIII1_a3] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5VIII1_f4 : row5VIII1.ang 4 = π - row5VIII1.ang 1 := by
  rw [row5VIII1_a4, row5VIII1_a1] <;> exact arccos_supp_of (by decide +kernel)

theorem row5VIII1_f5 : row5VIII1.ang 5 = π - row5VIII1.ang 0 := by
  rw [row5VIII1_a5, row5VIII1_a0] <;> exact arccos_supp_of (by decide +kernel)

theorem row5VIII1_f6 : row5VIII1.ang 6 = π / 2 := by
  rw [row5VIII1_a6] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5VIII1_f7 : row5VIII1.ang 7 = π / 4 := by
  rw [row5VIII1_a7] <;> exact arccos_pi_div_four_of (by decide +kernel)

theorem row5VIII1_f8 : row5VIII1.ang 8 = π / 4 := by
  rw [row5VIII1_a8] <;> exact arccos_pi_div_four_of (by decide +kernel)

theorem row5VIII1_cL0 : row5VIII1.holds (true, 0) := by
  show row5VIII1.len 0 = row5VIII1.len 0
  rw [row5VIII1_l0] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VIII1_cL1 : row5VIII1.holds (true, 1) := by
  show row5VIII1.len 1 = √(row5VIII1.len 0 ^ 2 + row5VIII1.len 2 ^ 2)
  rw [row5VIII1_l0, row5VIII1_l1, row5VIII1_l2, hyp_nf 1 1 (1 / 2) 5 (3 / 2) 1 (by decide +kernel)]

theorem row5VIII1_cL2 : row5VIII1.holds (true, 2) := by
  show row5VIII1.len 2 = row5VIII1.len 2
  rw [row5VIII1_l2] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VIII1_cL3 : row5VIII1.holds (true, 3) := by
  show row5VIII1.len 3 = row5VIII1.len 2
  rw [row5VIII1_l2, row5VIII1_l3] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VIII1_cL4 : row5VIII1.holds (true, 4) := by
  show row5VIII1.len 4 = √(row5VIII1.len 0 ^ 2 + row5VIII1.len 2 ^ 2)
  rw [row5VIII1_l0, row5VIII1_l2, row5VIII1_l4, hyp_nf 1 1 (1 / 2) 5 (3 / 2) 1 (by decide +kernel)]

theorem row5VIII1_cL5 : row5VIII1.holds (true, 5) := by
  show row5VIII1.len 5 = row5VIII1.len 0
  rw [row5VIII1_l0, row5VIII1_l5] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VIII1_cL6 : row5VIII1.holds (true, 6) := by
  show row5VIII1.len 6 = (row5VIII1.len 8 + (row5VIII1.len 6 - row5VIII1.len 8))
  rw [row5VIII1_l6, row5VIII1_l8] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VIII1_cL7 : row5VIII1.holds (true, 7) := by
  show row5VIII1.len 7 = (row5VIII1.len 8 + (((2 : ℚ) : ℝ) * (row5VIII1.len 6 - row5VIII1.len 8)))
  rw [row5VIII1_l6, row5VIII1_l7, row5VIII1_l8] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VIII1_cL8 : row5VIII1.holds (true, 8) := by
  show row5VIII1.len 8 = row5VIII1.len 8
  rw [row5VIII1_l8] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VIII1_nA0 : ¬ row5VIII1.holds (false, 0) := by
  show row5VIII1.ang 0 ≠ ((1 / 2 : ℚ) : ℝ) * π
  intro h
  push_cast at h
  have hn : row5VIII1.ang 0 ≠ π / 2 := by rw [row5VIII1_a0] <;> exact arccos_ne_pi_div_two_of (by decide +kernel)
  exact hn (by linarith [row5VIII1_f2, row5VIII1_f3, row5VIII1_f4, row5VIII1_f5, row5VIII1_f6, row5VIII1_f7, row5VIII1_f8, h])

theorem row5VIII1_cA1 : row5VIII1.holds (false, 1) := by
  show row5VIII1.ang 1 = row5VIII1.ang 1
  (try push_cast)
  linarith [row5VIII1_f2, row5VIII1_f3, row5VIII1_f4, row5VIII1_f5, row5VIII1_f6, row5VIII1_f7, row5VIII1_f8]

theorem row5VIII1_cA2 : row5VIII1.holds (false, 2) := by
  show row5VIII1.ang 2 = (((1 : ℚ) : ℝ) * π - row5VIII1.ang 3)
  (try push_cast)
  linarith [row5VIII1_f2, row5VIII1_f3, row5VIII1_f4, row5VIII1_f5, row5VIII1_f6, row5VIII1_f7, row5VIII1_f8]

theorem row5VIII1_cA3 : row5VIII1.holds (false, 3) := by
  show row5VIII1.ang 3 = row5VIII1.ang 3
  (try push_cast)
  linarith [row5VIII1_f2, row5VIII1_f3, row5VIII1_f4, row5VIII1_f5, row5VIII1_f6, row5VIII1_f7, row5VIII1_f8]

theorem row5VIII1_cA4 : row5VIII1.holds (false, 4) := by
  show row5VIII1.ang 4 = (((1 : ℚ) : ℝ) * π - row5VIII1.ang 1)
  (try push_cast)
  linarith [row5VIII1_f2, row5VIII1_f3, row5VIII1_f4, row5VIII1_f5, row5VIII1_f6, row5VIII1_f7, row5VIII1_f8]

theorem row5VIII1_nA5 : ¬ row5VIII1.holds (false, 5) := by
  show row5VIII1.ang 5 ≠ ((1 / 2 : ℚ) : ℝ) * π
  intro h
  push_cast at h
  have hn : row5VIII1.ang 0 ≠ π / 2 := by rw [row5VIII1_a0] <;> exact arccos_ne_pi_div_two_of (by decide +kernel)
  exact hn (by linarith [row5VIII1_f2, row5VIII1_f3, row5VIII1_f4, row5VIII1_f5, row5VIII1_f6, row5VIII1_f7, row5VIII1_f8, h])

theorem row5VIII1_cA6 : row5VIII1.holds (false, 6) := by
  show row5VIII1.ang 6 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VIII1_f2, row5VIII1_f3, row5VIII1_f4, row5VIII1_f5, row5VIII1_f6, row5VIII1_f7, row5VIII1_f8]

theorem row5VIII1_cA7 : row5VIII1.holds (false, 7) := by
  show row5VIII1.ang 7 = ((1 / 4 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VIII1_f2, row5VIII1_f3, row5VIII1_f4, row5VIII1_f5, row5VIII1_f6, row5VIII1_f7, row5VIII1_f8]

theorem row5VIII1_cA8 : row5VIII1.holds (false, 8) := by
  show row5VIII1.ang 8 = ((1 / 4 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VIII1_f2, row5VIII1_f3, row5VIII1_f4, row5VIII1_f5, row5VIII1_f6, row5VIII1_f7, row5VIII1_f8]

theorem row5VIII1_cells : ∀ c ∈ row5VIII1.cells, (row5VIII1.holds c ↔ (row5VIII1.sym, c) ∉ goldbergDisagreements) := by
  intro c hc
  rw [show row5VIII1.cells = [(true, 0), (true, 1), (true, 2), (true, 3), (true, 4), (true, 5), (true, 6), (true, 7), (true, 8), (false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 5), (false, 6), (false, 7), (false, 8)] by decide] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true row5VIII1_cL0 (by decide)
  · exact iff_of_true row5VIII1_cL1 (by decide)
  · exact iff_of_true row5VIII1_cL2 (by decide)
  · exact iff_of_true row5VIII1_cL3 (by decide)
  · exact iff_of_true row5VIII1_cL4 (by decide)
  · exact iff_of_true row5VIII1_cL5 (by decide)
  · exact iff_of_true row5VIII1_cL6 (by decide)
  · exact iff_of_true row5VIII1_cL7 (by decide)
  · exact iff_of_true row5VIII1_cL8 (by decide)
  · exact iff_of_false row5VIII1_nA0 (by decide)
  · exact iff_of_true row5VIII1_cA1 (by decide)
  · exact iff_of_true row5VIII1_cA2 (by decide)
  · exact iff_of_true row5VIII1_cA3 (by decide)
  · exact iff_of_true row5VIII1_cA4 (by decide)
  · exact iff_of_false row5VIII1_nA5 (by decide)
  · exact iff_of_true row5VIII1_cA6 (by decide)
  · exact iff_of_true row5VIII1_cA7 (by decide)
  · exact iff_of_true row5VIII1_cA8 (by decide)

theorem row5VIII1_sum : row5VIII1.angleSum = row5VIII1.trueSum.eval row5VIII1.adefs row5VIII1.ang := by
  show row5VIII1.ang 0 + (row5VIII1.ang 1 + (row5VIII1.ang 2 + (row5VIII1.ang 3 + (row5VIII1.ang 4 + (row5VIII1.ang 5 + (row5VIII1.ang 6 + (row5VIII1.ang 7 + (row5VIII1.ang 8 + (0))))))))) = ((4 : ℚ) : ℝ) * π
  push_cast
  linarith [row5VIII1_f2, row5VIII1_f3, row5VIII1_f4, row5VIII1_f5, row5VIII1_f6, row5VIII1_f7, row5VIII1_f8]

theorem row5VIII1_psum : (row5VIII1.angleSum = row5VIII1.printedSum.eval row5VIII1.adefs row5VIII1.ang ↔ row5VIII1.sym ≠ "5-VIII-0") := by
  refine iff_of_true ?_ (by decide)
  show row5VIII1.ang 0 + (row5VIII1.ang 1 + (row5VIII1.ang 2 + (row5VIII1.ang 3 + (row5VIII1.ang 4 + (row5VIII1.ang 5 + (row5VIII1.ang 6 + (row5VIII1.ang 7 + (row5VIII1.ang 8 + (0))))))))) = ((4 : ℚ) : ℝ) * π
  push_cast
  linarith [row5VIII1_f2, row5VIII1_f3, row5VIII1_f4, row5VIII1_f5, row5VIII1_f6, row5VIII1_f7, row5VIII1_f8]

theorem row5VIII1_rowsum : (row5VIII1.rowSum = row5VIII1.printedSum.eval row5VIII1.adefs row5VIII1.ang ↔ row5VIII1.sym ∉ ["5-I", "5-VIII-0"]) := by
  refine iff_of_true ?_ (by decide)
  show ((1 / 2 : ℚ) : ℝ) * π + (row5VIII1.ang 1 + ((((1 : ℚ) : ℝ) * π - row5VIII1.ang 3) + (row5VIII1.ang 3 + ((((1 : ℚ) : ℝ) * π - row5VIII1.ang 1) + (((1 / 2 : ℚ) : ℝ) * π + (((1 / 2 : ℚ) : ℝ) * π + (((1 / 4 : ℚ) : ℝ) * π + (((1 / 4 : ℚ) : ℝ) * π + (0))))))))) = ((4 : ℚ) : ℝ) * π
  push_cast
  linarith [row5VIII1_f2, row5VIII1_f3, row5VIII1_f4, row5VIII1_f5, row5VIII1_f6, row5VIII1_f7, row5VIII1_f8]

theorem row5VIII1_link : convexHull ℝ row5VIII1.cornerSet = row5VIII1.piece := by
  have h0 : framePt false ![0, 0, 0] = !₂[0, 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h1 : framePt false ![0, 1, 0] = !₂[0, (1), 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h2 : framePt false ![(1 / 2), 0, 1] = !₂[(1) * (1 / 2), 0, (1)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h3 : framePt false ![(7 / 4), 0, 0] = !₂[(4) / 2 - (1) * (1 / 2) / 2, 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h4 : framePt false ![(9 / 4), 1, 0] = !₂[(4) / 2 + (1) * (1 / 2) / 2, (1), 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h5 : framePt false ![(7 / 4), 0, 1] = !₂[(4) / 2 - (1) * (1 / 2) / 2, 0, (1)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  show convexHull ℝ {z | ∃ v ∈ [![0, 0, 0], ![0, 1, 0], ![(1 / 2), 0, 1], ![(7 / 4), 0, 0], ![(9 / 4), 1, 0], ![(7 / 4), 0, 1]], z = framePt false v} = goldberg5VIII1 1 (1 / 2) 4
  unfold goldberg5VIII1
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, h0, h1, h2, h3, h4, h5]
  all_goals tauto

theorem row5VIII1_edges : ∀ e < row5VIII1.angs.length, row5VIII1.isEdge e = true → IsEdgeOf (convexHull ℝ row5VIII1.cornerSet)
    (row5VIII1.pt (row5VIII1.edge e).1) (row5VIII1.pt (row5VIII1.edge e).2.1) (row5VIII1.pt (row5VIII1.edge e).2.2.1) (row5VIII1.pt (row5VIII1.edge e).2.2.2) := by
  intro e hlt he
  have hl : row5VIII1.angs.length = 9 := rfl
  rw [hl] at hlt
  interval_cases e
  · exact row5VIII1.isEdgeOf_of 0 (by decide +kernel)
  · exact row5VIII1.isEdgeOf_of 1 (by decide +kernel)
  · exact row5VIII1.isEdgeOf_of 2 (by decide +kernel)
  · exact row5VIII1.isEdgeOf_of 3 (by decide +kernel)
  · exact row5VIII1.isEdgeOf_of 4 (by decide +kernel)
  · exact row5VIII1.isEdgeOf_of 5 (by decide +kernel)
  · exact row5VIII1.isEdgeOf_of 6 (by decide +kernel)
  · exact row5VIII1.isEdgeOf_of 7 (by decide +kernel)
  · exact row5VIII1.isEdgeOf_of 8 (by decide +kernel)

/-! ### 5-VIII-0 -/


theorem row5VIII0_l0 : row5VIII0.len 0 = ((1 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VIII0.len_nf 0 1 1 (by decide +kernel)

theorem row5VIII0_l1 : row5VIII0.len 1 = ((3 / 2 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VIII0.len_nf 1 (3 / 2) 1 (by decide +kernel)

theorem row5VIII0_l2 : row5VIII0.len 2 = ((1 / 2 : ℚ) : ℝ) * √((5 : ℚ) : ℝ) := row5VIII0.len_nf 2 (1 / 2) 5 (by decide +kernel)

theorem row5VIII0_l3 : row5VIII0.len 3 = ((1 / 2 : ℚ) : ℝ) * √((5 : ℚ) : ℝ) := row5VIII0.len_nf 3 (1 / 2) 5 (by decide +kernel)

theorem row5VIII0_l4 : row5VIII0.len 4 = ((3 / 2 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VIII0.len_nf 4 (3 / 2) 1 (by decide +kernel)

theorem row5VIII0_l5 : row5VIII0.len 5 = ((1 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VIII0.len_nf 5 1 1 (by decide +kernel)

theorem row5VIII0_l6 : row5VIII0.len 6 = ((1 / 2 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VIII0.len_nf 6 (1 / 2) 1 (by decide +kernel)

theorem row5VIII0_l7 : row5VIII0.len 7 = ((1 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5VIII0.len_nf 7 1 1 (by decide +kernel)

theorem row5VIII0_a0 : row5VIII0.ang 0 = arccos (((1 / 4 : ℚ) : ℝ) / √((5 / 16 : ℚ) : ℝ)) :=
  row5VIII0.ang_nf 0 (1 / 4) (5 / 16) (by decide +kernel)

theorem row5VIII0_a1 : row5VIII0.ang 1 = arccos (((-2 / 9 : ℚ) : ℝ) / √((40 / 81 : ℚ) : ℝ)) :=
  row5VIII0.ang_nf 1 (-2 / 9) (40 / 81) (by decide +kernel)

theorem row5VIII0_a2 : row5VIII0.ang 2 = arccos (((0 : ℚ) : ℝ) / √((1 / 5 : ℚ) : ℝ)) :=
  row5VIII0.ang_nf 2 0 (1 / 5) (by decide +kernel)

theorem row5VIII0_a3 : row5VIII0.ang 3 = arccos (((0 : ℚ) : ℝ) / √((1 / 5 : ℚ) : ℝ)) :=
  row5VIII0.ang_nf 3 0 (1 / 5) (by decide +kernel)

theorem row5VIII0_a4 : row5VIII0.ang 4 = arccos (((2 / 9 : ℚ) : ℝ) / √((40 / 81 : ℚ) : ℝ)) :=
  row5VIII0.ang_nf 4 (2 / 9) (40 / 81) (by decide +kernel)

theorem row5VIII0_a5 : row5VIII0.ang 5 = arccos (((-1 / 4 : ℚ) : ℝ) / √((5 / 16 : ℚ) : ℝ)) :=
  row5VIII0.ang_nf 5 (-1 / 4) (5 / 16) (by decide +kernel)

theorem row5VIII0_a6 : row5VIII0.ang 6 = arccos (((0 : ℚ) : ℝ) / √((1 : ℚ) : ℝ)) :=
  row5VIII0.ang_nf 6 0 1 (by decide +kernel)

theorem row5VIII0_a7 : row5VIII0.ang 7 = arccos (((1 : ℚ) : ℝ) / √((2 : ℚ) : ℝ)) :=
  row5VIII0.ang_nf 7 1 2 (by decide +kernel)

theorem row5VIII0_f2 : row5VIII0.ang 2 = π / 2 := by
  rw [row5VIII0_a2] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5VIII0_f3 : row5VIII0.ang 3 = π / 2 := by
  rw [row5VIII0_a3] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5VIII0_f4 : row5VIII0.ang 4 = π - row5VIII0.ang 1 := by
  rw [row5VIII0_a4, row5VIII0_a1] <;> exact arccos_supp_of (by decide +kernel)

theorem row5VIII0_f5 : row5VIII0.ang 5 = π - row5VIII0.ang 0 := by
  rw [row5VIII0_a5, row5VIII0_a0] <;> exact arccos_supp_of (by decide +kernel)

theorem row5VIII0_f6 : row5VIII0.ang 6 = π / 2 := by
  rw [row5VIII0_a6] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5VIII0_f7 : row5VIII0.ang 7 = π / 4 := by
  rw [row5VIII0_a7] <;> exact arccos_pi_div_four_of (by decide +kernel)

theorem row5VIII0_cL0 : row5VIII0.holds (true, 0) := by
  show row5VIII0.len 0 = row5VIII0.len 0
  rw [row5VIII0_l0] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VIII0_cL1 : row5VIII0.holds (true, 1) := by
  show row5VIII0.len 1 = √(row5VIII0.len 0 ^ 2 + row5VIII0.len 2 ^ 2)
  rw [row5VIII0_l0, row5VIII0_l1, row5VIII0_l2, hyp_nf 1 1 (1 / 2) 5 (3 / 2) 1 (by decide +kernel)]

theorem row5VIII0_cL2 : row5VIII0.holds (true, 2) := by
  show row5VIII0.len 2 = row5VIII0.len 2
  rw [row5VIII0_l2] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VIII0_cL3 : row5VIII0.holds (true, 3) := by
  show row5VIII0.len 3 = row5VIII0.len 2
  rw [row5VIII0_l2, row5VIII0_l3] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VIII0_cL4 : row5VIII0.holds (true, 4) := by
  show row5VIII0.len 4 = √(row5VIII0.len 0 ^ 2 + row5VIII0.len 2 ^ 2)
  rw [row5VIII0_l0, row5VIII0_l2, row5VIII0_l4, hyp_nf 1 1 (1 / 2) 5 (3 / 2) 1 (by decide +kernel)]

theorem row5VIII0_cL5 : row5VIII0.holds (true, 5) := by
  show row5VIII0.len 5 = row5VIII0.len 0
  rw [row5VIII0_l0, row5VIII0_l5] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VIII0_cL6 : row5VIII0.holds (true, 6) := by
  show row5VIII0.len 6 = (((0 : ℚ) : ℝ) + row5VIII0.len 6)
  rw [row5VIII0_l6] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VIII0_cL7 : row5VIII0.holds (true, 7) := by
  show row5VIII0.len 7 = (((0 : ℚ) : ℝ) + (((2 : ℚ) : ℝ) * row5VIII0.len 6))
  rw [row5VIII0_l6, row5VIII0_l7] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5VIII0_cL8 : row5VIII0.holds (true, 8) := by
  show row5VIII0.len 8 = ((0 : ℚ) : ℝ)
  rw [row5VIII0.len_eq, show row5VIII0.lenQ 8 = 0 by decide +kernel]; push_cast; simp

theorem row5VIII0_nA0 : ¬ row5VIII0.holds (false, 0) := by
  show row5VIII0.ang 0 ≠ ((1 / 2 : ℚ) : ℝ) * π
  intro h
  push_cast at h
  have hn : row5VIII0.ang 0 ≠ π / 2 := by rw [row5VIII0_a0] <;> exact arccos_ne_pi_div_two_of (by decide +kernel)
  exact hn (by linarith [row5VIII0_f2, row5VIII0_f3, row5VIII0_f4, row5VIII0_f5, row5VIII0_f6, row5VIII0_f7, h])

theorem row5VIII0_cA1 : row5VIII0.holds (false, 1) := by
  show row5VIII0.ang 1 = row5VIII0.ang 1
  (try push_cast)
  linarith [row5VIII0_f2, row5VIII0_f3, row5VIII0_f4, row5VIII0_f5, row5VIII0_f6, row5VIII0_f7]

theorem row5VIII0_cA2 : row5VIII0.holds (false, 2) := by
  show row5VIII0.ang 2 = (((1 : ℚ) : ℝ) * π - row5VIII0.ang 3)
  (try push_cast)
  linarith [row5VIII0_f2, row5VIII0_f3, row5VIII0_f4, row5VIII0_f5, row5VIII0_f6, row5VIII0_f7]

theorem row5VIII0_cA3 : row5VIII0.holds (false, 3) := by
  show row5VIII0.ang 3 = row5VIII0.ang 3
  (try push_cast)
  linarith [row5VIII0_f2, row5VIII0_f3, row5VIII0_f4, row5VIII0_f5, row5VIII0_f6, row5VIII0_f7]

theorem row5VIII0_cA4 : row5VIII0.holds (false, 4) := by
  show row5VIII0.ang 4 = (((1 : ℚ) : ℝ) * π - row5VIII0.ang 1)
  (try push_cast)
  linarith [row5VIII0_f2, row5VIII0_f3, row5VIII0_f4, row5VIII0_f5, row5VIII0_f6, row5VIII0_f7]

theorem row5VIII0_nA5 : ¬ row5VIII0.holds (false, 5) := by
  show row5VIII0.ang 5 ≠ ((1 / 2 : ℚ) : ℝ) * π
  intro h
  push_cast at h
  have hn : row5VIII0.ang 0 ≠ π / 2 := by rw [row5VIII0_a0] <;> exact arccos_ne_pi_div_two_of (by decide +kernel)
  exact hn (by linarith [row5VIII0_f2, row5VIII0_f3, row5VIII0_f4, row5VIII0_f5, row5VIII0_f6, row5VIII0_f7, h])

theorem row5VIII0_cA6 : row5VIII0.holds (false, 6) := by
  show row5VIII0.ang 6 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VIII0_f2, row5VIII0_f3, row5VIII0_f4, row5VIII0_f5, row5VIII0_f6, row5VIII0_f7]

theorem row5VIII0_cA7 : row5VIII0.holds (false, 7) := by
  show row5VIII0.ang 7 = ((1 / 4 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5VIII0_f2, row5VIII0_f3, row5VIII0_f4, row5VIII0_f5, row5VIII0_f6, row5VIII0_f7]

theorem row5VIII0_cA8 : row5VIII0.holds (false, 8) := rfl

theorem row5VIII0_cells : ∀ c ∈ row5VIII0.cells, (row5VIII0.holds c ↔ (row5VIII0.sym, c) ∉ goldbergDisagreements) := by
  intro c hc
  rw [show row5VIII0.cells = [(true, 0), (true, 1), (true, 2), (true, 3), (true, 4), (true, 5), (true, 6), (true, 7), (true, 8), (false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 5), (false, 6), (false, 7), (false, 8)] by decide] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true row5VIII0_cL0 (by decide)
  · exact iff_of_true row5VIII0_cL1 (by decide)
  · exact iff_of_true row5VIII0_cL2 (by decide)
  · exact iff_of_true row5VIII0_cL3 (by decide)
  · exact iff_of_true row5VIII0_cL4 (by decide)
  · exact iff_of_true row5VIII0_cL5 (by decide)
  · exact iff_of_true row5VIII0_cL6 (by decide)
  · exact iff_of_true row5VIII0_cL7 (by decide)
  · exact iff_of_true row5VIII0_cL8 (by decide)
  · exact iff_of_false row5VIII0_nA0 (by decide)
  · exact iff_of_true row5VIII0_cA1 (by decide)
  · exact iff_of_true row5VIII0_cA2 (by decide)
  · exact iff_of_true row5VIII0_cA3 (by decide)
  · exact iff_of_true row5VIII0_cA4 (by decide)
  · exact iff_of_false row5VIII0_nA5 (by decide)
  · exact iff_of_true row5VIII0_cA6 (by decide)
  · exact iff_of_true row5VIII0_cA7 (by decide)
  · exact iff_of_true row5VIII0_cA8 (by decide)

theorem row5VIII0_sum : row5VIII0.angleSum = row5VIII0.trueSum.eval row5VIII0.adefs row5VIII0.ang := by
  show row5VIII0.ang 0 + (row5VIII0.ang 1 + (row5VIII0.ang 2 + (row5VIII0.ang 3 + (row5VIII0.ang 4 + (row5VIII0.ang 5 + (row5VIII0.ang 6 + (row5VIII0.ang 7 + (0)))))))) = ((15 / 4 : ℚ) : ℝ) * π
  push_cast
  linarith [row5VIII0_f2, row5VIII0_f3, row5VIII0_f4, row5VIII0_f5, row5VIII0_f6, row5VIII0_f7]

theorem row5VIII0_psum : (row5VIII0.angleSum = row5VIII0.printedSum.eval row5VIII0.adefs row5VIII0.ang ↔ row5VIII0.sym ≠ "5-VIII-0") := by
  refine iff_of_false ?_ (by decide)
  show row5VIII0.ang 0 + (row5VIII0.ang 1 + (row5VIII0.ang 2 + (row5VIII0.ang 3 + (row5VIII0.ang 4 + (row5VIII0.ang 5 + (row5VIII0.ang 6 + (row5VIII0.ang 7 + (0)))))))) ≠ ((4 : ℚ) : ℝ) * π
  intro h
  push_cast at h
  linarith [row5VIII0_f2, row5VIII0_f3, row5VIII0_f4, row5VIII0_f5, row5VIII0_f6, row5VIII0_f7, Real.pi_pos]

theorem row5VIII0_rowsum : (row5VIII0.rowSum = row5VIII0.printedSum.eval row5VIII0.adefs row5VIII0.ang ↔ row5VIII0.sym ∉ ["5-I", "5-VIII-0"]) := by
  refine iff_of_false ?_ (by decide)
  show ((1 / 2 : ℚ) : ℝ) * π + (row5VIII0.ang 1 + ((((1 : ℚ) : ℝ) * π - row5VIII0.ang 3) + (row5VIII0.ang 3 + ((((1 : ℚ) : ℝ) * π - row5VIII0.ang 1) + (((1 / 2 : ℚ) : ℝ) * π + (((1 / 2 : ℚ) : ℝ) * π + (((1 / 4 : ℚ) : ℝ) * π + (0 + (0))))))))) ≠ ((4 : ℚ) : ℝ) * π
  intro h
  push_cast at h
  linarith [row5VIII0_f2, row5VIII0_f3, row5VIII0_f4, row5VIII0_f5, row5VIII0_f6, row5VIII0_f7, h, Real.pi_pos]

theorem row5VIII0_link : convexHull ℝ row5VIII0.cornerSet = row5VIII0.piece := by
  have h0 : framePt false ![0, 0, 0] = !₂[0, 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h1 : framePt false ![0, 1, 0] = !₂[0, (1), 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h2 : framePt false ![(1 / 2), 0, 1] = !₂[(1) * (1 / 2), 0, (1)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h3 : framePt false ![(1 / 2), 0, 0] = !₂[(1) * (1 / 2), 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h4 : framePt false ![1, 1, 0] = !₂[2 * ((1) * (1 / 2)), (1), 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h5 : framePt false ![(1 / 2), 0, 1] = !₂[(1) * (1 / 2), 0, (1)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  show convexHull ℝ {z | ∃ v ∈ [![0, 0, 0], ![0, 1, 0], ![(1 / 2), 0, 1], ![(1 / 2), 0, 0], ![1, 1, 0], ![(1 / 2), 0, 1]], z = framePt false v} = goldberg5VIII0 1 (1 / 2)
  unfold goldberg5VIII0
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, h0, h1, h2, h3, h4, h5]
  all_goals tauto

theorem row5VIII0_edges : ∀ e < row5VIII0.angs.length, row5VIII0.isEdge e = true → IsEdgeOf (convexHull ℝ row5VIII0.cornerSet)
    (row5VIII0.pt (row5VIII0.edge e).1) (row5VIII0.pt (row5VIII0.edge e).2.1) (row5VIII0.pt (row5VIII0.edge e).2.2.1) (row5VIII0.pt (row5VIII0.edge e).2.2.2) := by
  intro e hlt he
  have hl : row5VIII0.angs.length = 9 := rfl
  rw [hl] at hlt
  interval_cases e
  · exact row5VIII0.isEdgeOf_of 0 (by decide +kernel)
  · exact row5VIII0.isEdgeOf_of 1 (by decide +kernel)
  · exact row5VIII0.isEdgeOf_of 2 (by decide +kernel)
  · exact row5VIII0.isEdgeOf_of 3 (by decide +kernel)
  · exact row5VIII0.isEdgeOf_of 4 (by decide +kernel)
  · exact row5VIII0.isEdgeOf_of 5 (by decide +kernel)
  · exact row5VIII0.isEdgeOf_of 6 (by decide +kernel)
  · exact row5VIII0.isEdgeOf_of 7 (by decide +kernel)
  · exact absurd he (by decide)

/-! ### 5-IX -/


theorem row5IX_l0 : row5IX.len 0 = ((1 : ℚ) : ℝ) * √((5 : ℚ) : ℝ) := row5IX.len_nf 0 1 5 (by decide +kernel)

theorem row5IX_l1 : row5IX.len 1 = ((3 / 2 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5IX.len_nf 1 (3 / 2) 1 (by decide +kernel)

theorem row5IX_l2 : row5IX.len 2 = ((3 / 2 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5IX.len_nf 2 (3 / 2) 1 (by decide +kernel)

theorem row5IX_l3 : row5IX.len 3 = ((2 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5IX.len_nf 3 2 1 (by decide +kernel)

theorem row5IX_l4 : row5IX.len 4 = ((1 : ℚ) : ℝ) * √((3 : ℚ) : ℝ) := row5IX.len_nf 4 1 3 (by decide +kernel)

theorem row5IX_l5 : row5IX.len 5 = ((1 : ℚ) : ℝ) * √((3 : ℚ) : ℝ) := row5IX.len_nf 5 1 3 (by decide +kernel)

theorem row5IX_l6 : row5IX.len 6 = ((3 / 2 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5IX.len_nf 6 (3 / 2) 1 (by decide +kernel)

theorem row5IX_l7 : row5IX.len 7 = ((1 / 2 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5IX.len_nf 7 (1 / 2) 1 (by decide +kernel)

theorem row5IX_a0 : row5IX.ang 0 = arccos (((0 : ℚ) : ℝ) / √((9 / 5 : ℚ) : ℝ)) :=
  row5IX.ang_nf 0 0 (9 / 5) (by decide +kernel)

theorem row5IX_a1 : row5IX.ang 1 = arccos (((-2 / 9 : ℚ) : ℝ) / √((40 / 81 : ℚ) : ℝ)) :=
  row5IX.ang_nf 1 (-2 / 9) (40 / 81) (by decide +kernel)

theorem row5IX_a2 : row5IX.ang 2 = arccos (((2 / 3 : ℚ) : ℝ) / √((40 / 9 : ℚ) : ℝ)) :=
  row5IX.ang_nf 2 (2 / 3) (40 / 9) (by decide +kernel)

theorem row5IX_a3 : row5IX.ang 3 = arccos (((3 / 2 : ℚ) : ℝ) / √((9 / 2 : ℚ) : ℝ)) :=
  row5IX.ang_nf 3 (3 / 2) (9 / 2) (by decide +kernel)

theorem row5IX_a4 : row5IX.ang 4 = arccos (((-1 / 3 : ℚ) : ℝ) / √((4 / 9 : ℚ) : ℝ)) :=
  row5IX.ang_nf 4 (-1 / 3) (4 / 9) (by decide +kernel)

theorem row5IX_a5 : row5IX.ang 5 = arccos (((-1 : ℚ) : ℝ) / √((4 : ℚ) : ℝ)) :=
  row5IX.ang_nf 5 (-1) 4 (by decide +kernel)

theorem row5IX_a6 : row5IX.ang 6 = arccos (((2 : ℚ) : ℝ) / √((8 : ℚ) : ℝ)) :=
  row5IX.ang_nf 6 2 8 (by decide +kernel)

theorem row5IX_a7 : row5IX.ang 7 = arccos (((2 : ℚ) : ℝ) / √((8 : ℚ) : ℝ)) :=
  row5IX.ang_nf 7 2 8 (by decide +kernel)

theorem row5IX_f0 : row5IX.ang 0 = π / 2 := by
  rw [row5IX_a0] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5IX_f2 : row5IX.ang 2 = π - row5IX.ang 1 := by
  rw [row5IX_a2, row5IX_a1] <;> exact arccos_supp_of (by decide +kernel)

theorem row5IX_f3 : row5IX.ang 3 = π / 4 := by
  rw [row5IX_a3] <;> exact arccos_pi_div_four_of (by decide +kernel)

theorem row5IX_f4 : row5IX.ang 4 = 2 * π / 3 := by
  rw [row5IX_a4] <;> exact arccos_two_pi_div_three_of (by decide +kernel)

theorem row5IX_f5 : row5IX.ang 5 = 2 * π / 3 := by
  rw [row5IX_a5] <;> exact arccos_two_pi_div_three_of (by decide +kernel)

theorem row5IX_f6 : row5IX.ang 6 = π / 4 := by
  rw [row5IX_a6] <;> exact arccos_pi_div_four_of (by decide +kernel)

theorem row5IX_f7 : row5IX.ang 7 = π / 4 := by
  rw [row5IX_a7] <;> exact arccos_pi_div_four_of (by decide +kernel)

theorem row5IX_cL0 : row5IX.holds (true, 0) := by
  show row5IX.len 0 = row5IX.len 0
  rw [row5IX_l0] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5IX_cL1 : row5IX.holds (true, 1) := by
  show row5IX.len 1 = row5IX.len 1
  rw [row5IX_l1] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5IX_cL2 : row5IX.holds (true, 2) := by
  show row5IX.len 2 = row5IX.len 1
  rw [row5IX_l1, row5IX_l2] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5IX_cL3 : row5IX.holds (true, 3) := by
  show row5IX.len 3 = ((2 : ℚ) : ℝ)
  rw [row5IX_l3] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5IX_cL4 : row5IX.holds (true, 4) := by
  show row5IX.len 4 = √((3 : ℚ) : ℝ)
  rw [row5IX_l4] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5IX_cL5 : row5IX.holds (true, 5) := by
  show row5IX.len 5 = √((3 : ℚ) : ℝ)
  rw [row5IX_l5] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5IX_cL6 : row5IX.holds (true, 6) := by
  show row5IX.len 6 = (((2 : ℚ) : ℝ) - row5IX.len 7)
  rw [row5IX_l6, row5IX_l7] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5IX_cL7 : row5IX.holds (true, 7) := by
  show row5IX.len 7 = row5IX.len 7
  rw [row5IX_l7] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5IX_cL8 : row5IX.holds (true, 8) := by
  show row5IX.len 8 = ((0 : ℚ) : ℝ)
  rw [row5IX.len_eq, show row5IX.lenQ 8 = 0 by decide +kernel]; push_cast; simp

theorem row5IX_cA0 : row5IX.holds (false, 0) := by
  show row5IX.ang 0 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5IX_f0, row5IX_f2, row5IX_f3, row5IX_f4, row5IX_f5, row5IX_f6, row5IX_f7]

theorem row5IX_cA1 : row5IX.holds (false, 1) := by
  show row5IX.ang 1 = row5IX.ang 1
  (try push_cast)
  linarith [row5IX_f0, row5IX_f2, row5IX_f3, row5IX_f4, row5IX_f5, row5IX_f6, row5IX_f7]

theorem row5IX_cA2 : row5IX.holds (false, 2) := by
  show row5IX.ang 2 = (((1 : ℚ) : ℝ) * π - row5IX.ang 1)
  (try push_cast)
  linarith [row5IX_f0, row5IX_f2, row5IX_f3, row5IX_f4, row5IX_f5, row5IX_f6, row5IX_f7]

theorem row5IX_cA3 : row5IX.holds (false, 3) := by
  show row5IX.ang 3 = ((1 / 4 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5IX_f0, row5IX_f2, row5IX_f3, row5IX_f4, row5IX_f5, row5IX_f6, row5IX_f7]

theorem row5IX_cA4 : row5IX.holds (false, 4) := by
  show row5IX.ang 4 = ((2 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5IX_f0, row5IX_f2, row5IX_f3, row5IX_f4, row5IX_f5, row5IX_f6, row5IX_f7]

theorem row5IX_cA5 : row5IX.holds (false, 5) := by
  show row5IX.ang 5 = ((2 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5IX_f0, row5IX_f2, row5IX_f3, row5IX_f4, row5IX_f5, row5IX_f6, row5IX_f7]

theorem row5IX_cA6 : row5IX.holds (false, 6) := by
  show row5IX.ang 6 = ((1 / 4 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5IX_f0, row5IX_f2, row5IX_f3, row5IX_f4, row5IX_f5, row5IX_f6, row5IX_f7]

theorem row5IX_cA7 : row5IX.holds (false, 7) := by
  show row5IX.ang 7 = ((1 / 4 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5IX_f0, row5IX_f2, row5IX_f3, row5IX_f4, row5IX_f5, row5IX_f6, row5IX_f7]

theorem row5IX_cA8 : row5IX.holds (false, 8) := rfl

theorem row5IX_cells : ∀ c ∈ row5IX.cells, (row5IX.holds c ↔ (row5IX.sym, c) ∉ goldbergDisagreements) := by
  intro c hc
  rw [show row5IX.cells = [(true, 0), (true, 1), (true, 2), (true, 3), (true, 4), (true, 5), (true, 6), (true, 7), (true, 8), (false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 5), (false, 6), (false, 7), (false, 8)] by decide] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true row5IX_cL0 (by decide)
  · exact iff_of_true row5IX_cL1 (by decide)
  · exact iff_of_true row5IX_cL2 (by decide)
  · exact iff_of_true row5IX_cL3 (by decide)
  · exact iff_of_true row5IX_cL4 (by decide)
  · exact iff_of_true row5IX_cL5 (by decide)
  · exact iff_of_true row5IX_cL6 (by decide)
  · exact iff_of_true row5IX_cL7 (by decide)
  · exact iff_of_true row5IX_cL8 (by decide)
  · exact iff_of_true row5IX_cA0 (by decide)
  · exact iff_of_true row5IX_cA1 (by decide)
  · exact iff_of_true row5IX_cA2 (by decide)
  · exact iff_of_true row5IX_cA3 (by decide)
  · exact iff_of_true row5IX_cA4 (by decide)
  · exact iff_of_true row5IX_cA5 (by decide)
  · exact iff_of_true row5IX_cA6 (by decide)
  · exact iff_of_true row5IX_cA7 (by decide)
  · exact iff_of_true row5IX_cA8 (by decide)

theorem row5IX_sum : row5IX.angleSum = row5IX.trueSum.eval row5IX.adefs row5IX.ang := by
  show row5IX.ang 0 + (row5IX.ang 1 + (row5IX.ang 2 + (row5IX.ang 3 + (row5IX.ang 4 + (row5IX.ang 5 + (row5IX.ang 6 + (row5IX.ang 7 + (0)))))))) = ((43 / 12 : ℚ) : ℝ) * π
  push_cast
  linarith [row5IX_f0, row5IX_f2, row5IX_f3, row5IX_f4, row5IX_f5, row5IX_f6, row5IX_f7]

theorem row5IX_psum : (row5IX.angleSum = row5IX.printedSum.eval row5IX.adefs row5IX.ang ↔ row5IX.sym ≠ "5-VIII-0") := by
  refine iff_of_true ?_ (by decide)
  show row5IX.ang 0 + (row5IX.ang 1 + (row5IX.ang 2 + (row5IX.ang 3 + (row5IX.ang 4 + (row5IX.ang 5 + (row5IX.ang 6 + (row5IX.ang 7 + (0)))))))) = ((43 / 12 : ℚ) : ℝ) * π
  push_cast
  linarith [row5IX_f0, row5IX_f2, row5IX_f3, row5IX_f4, row5IX_f5, row5IX_f6, row5IX_f7]

theorem row5IX_rowsum : (row5IX.rowSum = row5IX.printedSum.eval row5IX.adefs row5IX.ang ↔ row5IX.sym ∉ ["5-I", "5-VIII-0"]) := by
  refine iff_of_true ?_ (by decide)
  show ((1 / 2 : ℚ) : ℝ) * π + (row5IX.ang 1 + ((((1 : ℚ) : ℝ) * π - row5IX.ang 1) + (((1 / 4 : ℚ) : ℝ) * π + (((2 / 3 : ℚ) : ℝ) * π + (((2 / 3 : ℚ) : ℝ) * π + (((1 / 4 : ℚ) : ℝ) * π + (((1 / 4 : ℚ) : ℝ) * π + (0 + (0))))))))) = ((43 / 12 : ℚ) : ℝ) * π
  push_cast
  linarith [row5IX_f0, row5IX_f2, row5IX_f3, row5IX_f4, row5IX_f5, row5IX_f6, row5IX_f7]

theorem row5IX_link : convexHull ℝ row5IX.cornerSet = row5IX.piece := by
  have h0 : framePt false ![(-1), (1 / 2), (-1)] = !₂[-1, 1 - (1 / 2), -1] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h1 : framePt false ![1, (-1 / 2), (-1)] = !₂[1, (1 / 2) - 1, -1] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h2 : framePt false ![0, 0, 0] = !₂[0, 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h3 : framePt false ![(-1), (-1), (-1)] = !₂[-1, -1, -1] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h4 : framePt false ![1, (-1), (-1)] = !₂[1, -1, -1] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h5 : framePt false ![0, 0, 0] = !₂[0, 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  show convexHull ℝ {z | ∃ v ∈ [![(-1), (1 / 2), (-1)], ![1, (-1 / 2), (-1)], ![0, 0, 0], ![(-1), (-1), (-1)], ![1, (-1), (-1)], ![0, 0, 0]], z = framePt false v} = goldberg5IX (1 / 2)
  unfold goldberg5IX
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, h0, h1, h2, h3, h4, h5]
  all_goals tauto

theorem row5IX_edges : ∀ e < row5IX.angs.length, row5IX.isEdge e = true → IsEdgeOf (convexHull ℝ row5IX.cornerSet)
    (row5IX.pt (row5IX.edge e).1) (row5IX.pt (row5IX.edge e).2.1) (row5IX.pt (row5IX.edge e).2.2.1) (row5IX.pt (row5IX.edge e).2.2.2) := by
  intro e hlt he
  have hl : row5IX.angs.length = 9 := rfl
  rw [hl] at hlt
  interval_cases e
  · exact row5IX.isEdgeOf_of 0 (by decide +kernel)
  · exact row5IX.isEdgeOf_of 1 (by decide +kernel)
  · exact row5IX.isEdgeOf_of 2 (by decide +kernel)
  · exact row5IX.isEdgeOf_of 3 (by decide +kernel)
  · exact row5IX.isEdgeOf_of 4 (by decide +kernel)
  · exact row5IX.isEdgeOf_of 5 (by decide +kernel)
  · exact row5IX.isEdgeOf_of 6 (by decide +kernel)
  · exact row5IX.isEdgeOf_of 7 (by decide +kernel)
  · exact absurd he (by decide)

/-! ### 5-X -/


theorem row5X_l0 : row5X.len 0 = ((1 / 2 : ℚ) : ℝ) * √((11 : ℚ) : ℝ) := row5X.len_nf 0 (1 / 2) 11 (by decide +kernel)

theorem row5X_l1 : row5X.len 1 = ((1 / 4 : ℚ) : ℝ) * √((43 : ℚ) : ℝ) := row5X.len_nf 1 (1 / 4) 43 (by decide +kernel)

theorem row5X_l2 : row5X.len 2 = ((1 / 4 : ℚ) : ℝ) * √((43 : ℚ) : ℝ) := row5X.len_nf 2 (1 / 4) 43 (by decide +kernel)

theorem row5X_l3 : row5X.len 3 = ((1 : ℚ) : ℝ) * √((3 : ℚ) : ℝ) := row5X.len_nf 3 1 3 (by decide +kernel)

theorem row5X_l4 : row5X.len 4 = ((1 : ℚ) : ℝ) * √((3 : ℚ) : ℝ) := row5X.len_nf 4 1 3 (by decide +kernel)

theorem row5X_l5 : row5X.len 5 = ((2 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5X.len_nf 5 2 1 (by decide +kernel)

theorem row5X_l6 : row5X.len 6 = ((3 / 4 : ℚ) : ℝ) * √((3 : ℚ) : ℝ) := row5X.len_nf 6 (3 / 4) 3 (by decide +kernel)

theorem row5X_l7 : row5X.len 7 = ((1 / 4 : ℚ) : ℝ) * √((3 : ℚ) : ℝ) := row5X.len_nf 7 (1 / 4) 3 (by decide +kernel)

theorem row5X_a0 : row5X.ang 0 = arccos (((0 : ℚ) : ℝ) / √((36 / 11 : ℚ) : ℝ)) :=
  row5X.ang_nf 0 0 (36 / 11) (by decide +kernel)

theorem row5X_a1 : row5X.ang 1 = arccos (((-4 / 43 : ℚ) : ℝ) / √((704 / 1849 : ℚ) : ℝ)) :=
  row5X.ang_nf 1 (-4 / 43) (704 / 1849) (by decide +kernel)

theorem row5X_a2 : row5X.ang 2 = arccos (((12 / 43 : ℚ) : ℝ) / √((6336 / 1849 : ℚ) : ℝ)) :=
  row5X.ang_nf 2 (12 / 43) (6336 / 1849) (by decide +kernel)

theorem row5X_a3 : row5X.ang 3 = arccos (((1 : ℚ) : ℝ) / √((4 : ℚ) : ℝ)) :=
  row5X.ang_nf 3 1 4 (by decide +kernel)

theorem row5X_a4 : row5X.ang 4 = arccos (((-1 / 3 : ℚ) : ℝ) / √((4 / 9 : ℚ) : ℝ)) :=
  row5X.ang_nf 4 (-1 / 3) (4 / 9) (by decide +kernel)

theorem row5X_a5 : row5X.ang 5 = arccos (((0 : ℚ) : ℝ) / √((9 / 4 : ℚ) : ℝ)) :=
  row5X.ang_nf 5 0 (9 / 4) (by decide +kernel)

theorem row5X_a6 : row5X.ang 6 = arccos (((4 / 3 : ℚ) : ℝ) / √((64 / 9 : ℚ) : ℝ)) :=
  row5X.ang_nf 6 (4 / 3) (64 / 9) (by decide +kernel)

theorem row5X_a7 : row5X.ang 7 = arccos (((4 / 3 : ℚ) : ℝ) / √((64 / 9 : ℚ) : ℝ)) :=
  row5X.ang_nf 7 (4 / 3) (64 / 9) (by decide +kernel)

theorem row5X_f0 : row5X.ang 0 = π / 2 := by
  rw [row5X_a0] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5X_f2 : row5X.ang 2 = π - row5X.ang 1 := by
  rw [row5X_a2, row5X_a1] <;> exact arccos_supp_of (by decide +kernel)

theorem row5X_f3 : row5X.ang 3 = π / 3 := by
  rw [row5X_a3] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5X_f4 : row5X.ang 4 = 2 * π / 3 := by
  rw [row5X_a4] <;> exact arccos_two_pi_div_three_of (by decide +kernel)

theorem row5X_f5 : row5X.ang 5 = π / 2 := by
  rw [row5X_a5] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5X_f6 : row5X.ang 6 = π / 3 := by
  rw [row5X_a6] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5X_f7 : row5X.ang 7 = π / 3 := by
  rw [row5X_a7] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5X_cL0 : row5X.holds (true, 0) := by
  show row5X.len 0 = row5X.len 0
  rw [row5X_l0] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5X_cL1 : row5X.holds (true, 1) := by
  show row5X.len 1 = row5X.len 1
  rw [row5X_l1] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5X_cL2 : row5X.holds (true, 2) := by
  show row5X.len 2 = row5X.len 1
  rw [row5X_l1, row5X_l2] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5X_cL3 : row5X.holds (true, 3) := by
  show row5X.len 3 = √((3 : ℚ) : ℝ)
  rw [row5X_l3] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5X_cL4 : row5X.holds (true, 4) := by
  show row5X.len 4 = √((3 : ℚ) : ℝ)
  rw [row5X_l4] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5X_cL5 : row5X.holds (true, 5) := by
  show row5X.len 5 = ((2 : ℚ) : ℝ)
  rw [row5X_l5] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5X_cL6 : row5X.holds (true, 6) := by
  show row5X.len 6 = (√((3 : ℚ) : ℝ) - row5X.len 7)
  rw [row5X_l6, row5X_l7] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5X_cL7 : row5X.holds (true, 7) := by
  show row5X.len 7 = row5X.len 7
  rw [row5X_l7] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5X_cL8 : row5X.holds (true, 8) := by
  show row5X.len 8 = ((0 : ℚ) : ℝ)
  rw [row5X.len_eq, show row5X.lenQ 8 = 0 by decide +kernel]; push_cast; simp

theorem row5X_cA0 : row5X.holds (false, 0) := by
  show row5X.ang 0 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5X_f0, row5X_f2, row5X_f3, row5X_f4, row5X_f5, row5X_f6, row5X_f7]

theorem row5X_cA1 : row5X.holds (false, 1) := by
  show row5X.ang 1 = row5X.ang 1
  (try push_cast)
  linarith [row5X_f0, row5X_f2, row5X_f3, row5X_f4, row5X_f5, row5X_f6, row5X_f7]

theorem row5X_cA2 : row5X.holds (false, 2) := by
  show row5X.ang 2 = (((1 : ℚ) : ℝ) * π - row5X.ang 1)
  (try push_cast)
  linarith [row5X_f0, row5X_f2, row5X_f3, row5X_f4, row5X_f5, row5X_f6, row5X_f7]

theorem row5X_cA3 : row5X.holds (false, 3) := by
  show row5X.ang 3 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5X_f0, row5X_f2, row5X_f3, row5X_f4, row5X_f5, row5X_f6, row5X_f7]

theorem row5X_cA4 : row5X.holds (false, 4) := by
  show row5X.ang 4 = ((2 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5X_f0, row5X_f2, row5X_f3, row5X_f4, row5X_f5, row5X_f6, row5X_f7]

theorem row5X_cA5 : row5X.holds (false, 5) := by
  show row5X.ang 5 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5X_f0, row5X_f2, row5X_f3, row5X_f4, row5X_f5, row5X_f6, row5X_f7]

theorem row5X_cA6 : row5X.holds (false, 6) := by
  show row5X.ang 6 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5X_f0, row5X_f2, row5X_f3, row5X_f4, row5X_f5, row5X_f6, row5X_f7]

theorem row5X_cA7 : row5X.holds (false, 7) := by
  show row5X.ang 7 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5X_f0, row5X_f2, row5X_f3, row5X_f4, row5X_f5, row5X_f6, row5X_f7]

theorem row5X_cA8 : row5X.holds (false, 8) := rfl

theorem row5X_cells : ∀ c ∈ row5X.cells, (row5X.holds c ↔ (row5X.sym, c) ∉ goldbergDisagreements) := by
  intro c hc
  rw [show row5X.cells = [(true, 0), (true, 1), (true, 2), (true, 3), (true, 4), (true, 5), (true, 6), (true, 7), (true, 8), (false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 5), (false, 6), (false, 7), (false, 8)] by decide] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true row5X_cL0 (by decide)
  · exact iff_of_true row5X_cL1 (by decide)
  · exact iff_of_true row5X_cL2 (by decide)
  · exact iff_of_true row5X_cL3 (by decide)
  · exact iff_of_true row5X_cL4 (by decide)
  · exact iff_of_true row5X_cL5 (by decide)
  · exact iff_of_true row5X_cL6 (by decide)
  · exact iff_of_true row5X_cL7 (by decide)
  · exact iff_of_true row5X_cL8 (by decide)
  · exact iff_of_true row5X_cA0 (by decide)
  · exact iff_of_true row5X_cA1 (by decide)
  · exact iff_of_true row5X_cA2 (by decide)
  · exact iff_of_true row5X_cA3 (by decide)
  · exact iff_of_true row5X_cA4 (by decide)
  · exact iff_of_true row5X_cA5 (by decide)
  · exact iff_of_true row5X_cA6 (by decide)
  · exact iff_of_true row5X_cA7 (by decide)
  · exact iff_of_true row5X_cA8 (by decide)

theorem row5X_sum : row5X.angleSum = row5X.trueSum.eval row5X.adefs row5X.ang := by
  show row5X.ang 0 + (row5X.ang 1 + (row5X.ang 2 + (row5X.ang 3 + (row5X.ang 4 + (row5X.ang 5 + (row5X.ang 6 + (row5X.ang 7 + (0)))))))) = ((11 / 3 : ℚ) : ℝ) * π
  push_cast
  linarith [row5X_f0, row5X_f2, row5X_f3, row5X_f4, row5X_f5, row5X_f6, row5X_f7]

theorem row5X_psum : (row5X.angleSum = row5X.printedSum.eval row5X.adefs row5X.ang ↔ row5X.sym ≠ "5-VIII-0") := by
  refine iff_of_true ?_ (by decide)
  show row5X.ang 0 + (row5X.ang 1 + (row5X.ang 2 + (row5X.ang 3 + (row5X.ang 4 + (row5X.ang 5 + (row5X.ang 6 + (row5X.ang 7 + (0)))))))) = ((11 / 3 : ℚ) : ℝ) * π
  push_cast
  linarith [row5X_f0, row5X_f2, row5X_f3, row5X_f4, row5X_f5, row5X_f6, row5X_f7]

theorem row5X_rowsum : (row5X.rowSum = row5X.printedSum.eval row5X.adefs row5X.ang ↔ row5X.sym ∉ ["5-I", "5-VIII-0"]) := by
  refine iff_of_true ?_ (by decide)
  show ((1 / 2 : ℚ) : ℝ) * π + (row5X.ang 1 + ((((1 : ℚ) : ℝ) * π - row5X.ang 1) + (((1 / 3 : ℚ) : ℝ) * π + (((2 / 3 : ℚ) : ℝ) * π + (((1 / 2 : ℚ) : ℝ) * π + (((1 / 3 : ℚ) : ℝ) * π + (((1 / 3 : ℚ) : ℝ) * π + (0 + (0))))))))) = ((11 / 3 : ℚ) : ℝ) * π
  push_cast
  linarith [row5X_f0, row5X_f2, row5X_f3, row5X_f4, row5X_f5, row5X_f6, row5X_f7]

theorem row5X_link : convexHull ℝ row5X.cornerSet = row5X.piece := by
  have h0 : framePt false ![(3 / 4), (5 / 4), (3 / 4)] = !₂[1 - (1 / 4), 1 + (1 / 4), 1 - (1 / 4)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h1 : framePt false ![(5 / 4), (3 / 4), (-3 / 4)] = !₂[1 + (1 / 4), 1 - (1 / 4), (1 / 4) - 1] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h2 : framePt false ![0, 0, 0] = !₂[0, 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h3 : framePt false ![0, 2, 0] = !₂[0, 2, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h4 : framePt false ![1, 1, (-1)] = !₂[1, 1, -1] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h5 : framePt false ![0, 0, 0] = !₂[0, 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  show convexHull ℝ {z | ∃ v ∈ [![(3 / 4), (5 / 4), (3 / 4)], ![(5 / 4), (3 / 4), (-3 / 4)], ![0, 0, 0], ![0, 2, 0], ![1, 1, (-1)], ![0, 0, 0]], z = framePt false v} = goldberg5X (1 / 4)
  unfold goldberg5X
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, h0, h1, h2, h3, h4, h5]
  all_goals tauto

theorem row5X_edges : ∀ e < row5X.angs.length, row5X.isEdge e = true → IsEdgeOf (convexHull ℝ row5X.cornerSet)
    (row5X.pt (row5X.edge e).1) (row5X.pt (row5X.edge e).2.1) (row5X.pt (row5X.edge e).2.2.1) (row5X.pt (row5X.edge e).2.2.2) := by
  intro e hlt he
  have hl : row5X.angs.length = 9 := rfl
  rw [hl] at hlt
  interval_cases e
  · exact row5X.isEdgeOf_of 0 (by decide +kernel)
  · exact row5X.isEdgeOf_of 1 (by decide +kernel)
  · exact row5X.isEdgeOf_of 2 (by decide +kernel)
  · exact row5X.isEdgeOf_of 3 (by decide +kernel)
  · exact row5X.isEdgeOf_of 4 (by decide +kernel)
  · exact row5X.isEdgeOf_of 5 (by decide +kernel)
  · exact row5X.isEdgeOf_of 6 (by decide +kernel)
  · exact row5X.isEdgeOf_of 7 (by decide +kernel)
  · exact absurd he (by decide)

/-! ### 5-XI -/


theorem row5XI_l0 : row5XI.len 0 = ((2 / 3 : ℚ) : ℝ) * √((2 : ℚ) : ℝ) := row5XI.len_nf 0 (2 / 3) 2 (by decide +kernel)

theorem row5XI_l1 : row5XI.len 1 = ((1 / 12 : ℚ) : ℝ) * √((65 : ℚ) : ℝ) := row5XI.len_nf 1 (1 / 12) 65 (by decide +kernel)

theorem row5XI_l2 : row5XI.len 2 = ((3 / 4 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5XI.len_nf 2 (3 / 4) 1 (by decide +kernel)

theorem row5XI_l3 : row5XI.len 3 = ((1 / 4 : ℚ) : ℝ) * √((5 : ℚ) : ℝ) := row5XI.len_nf 3 (1 / 4) 5 (by decide +kernel)

theorem row5XI_l4 : row5XI.len 4 = ((1 / 12 : ℚ) : ℝ) * √((29 : ℚ) : ℝ) := row5XI.len_nf 4 (1 / 12) 29 (by decide +kernel)

theorem row5XI_l5 : row5XI.len 5 = ((1 / 3 : ℚ) : ℝ) * √((2 : ℚ) : ℝ) := row5XI.len_nf 5 (1 / 3) 2 (by decide +kernel)

theorem row5XI_l6 : row5XI.len 6 = ((1 / 2 : ℚ) : ℝ) * √((5 : ℚ) : ℝ) := row5XI.len_nf 6 (1 / 2) 5 (by decide +kernel)

theorem row5XI_l7 : row5XI.len 7 = ((1 / 12 : ℚ) : ℝ) * √((29 : ℚ) : ℝ) := row5XI.len_nf 7 (1 / 12) 29 (by decide +kernel)

theorem row5XI_l8 : row5XI.len 8 = ((1 / 12 : ℚ) : ℝ) * √((65 : ℚ) : ℝ) := row5XI.len_nf 8 (1 / 12) 65 (by decide +kernel)

theorem row5XI_a0 : row5XI.ang 0 = arccos (((0 : ℚ) : ℝ) / √((27 / 128 : ℚ) : ℝ)) :=
  row5XI.ang_nf 0 0 (27 / 128) (by decide +kernel)

theorem row5XI_a1 : row5XI.ang 1 = arccos (((-9 / 130 : ℚ) : ℝ) / √((459 / 4225 : ℚ) : ℝ)) :=
  row5XI.ang_nf 1 (-9 / 130) (459 / 4225) (by decide +kernel)

theorem row5XI_a2 : row5XI.ang 2 = arccos (((1 / 3 : ℚ) : ℝ) / √((4 / 9 : ℚ) : ℝ)) :=
  row5XI.ang_nf 2 (1 / 3) (4 / 9) (by decide +kernel)

theorem row5XI_a3 : row5XI.ang 3 = arccos (((1 / 10 : ℚ) : ℝ) / √((4 / 25 : ℚ) : ℝ)) :=
  row5XI.ang_nf 3 (1 / 10) (4 / 25) (by decide +kernel)

theorem row5XI_a4 : row5XI.ang 4 = arccos (((-7 / 58 : ℚ) : ℝ) / √((34 / 841 : ℚ) : ℝ)) :=
  row5XI.ang_nf 4 (-7 / 58) (34 / 841) (by decide +kernel)

theorem row5XI_a5 : row5XI.ang 5 = arccos (((0 : ℚ) : ℝ) / √((27 / 128 : ℚ) : ℝ)) :=
  row5XI.ang_nf 5 0 (27 / 128) (by decide +kernel)

theorem row5XI_a6 : row5XI.ang 6 = arccos (((3 / 10 : ℚ) : ℝ) / √((6 / 25 : ℚ) : ℝ)) :=
  row5XI.ang_nf 6 (3 / 10) (6 / 25) (by decide +kernel)

theorem row5XI_a7 : row5XI.ang 7 = arccos (((21 / 58 : ℚ) : ℝ) / √((306 / 841 : ℚ) : ℝ)) :=
  row5XI.ang_nf 7 (21 / 58) (306 / 841) (by decide +kernel)

theorem row5XI_a8 : row5XI.ang 8 = arccos (((6 / 65 : ℚ) : ℝ) / √((816 / 4225 : ℚ) : ℝ)) :=
  row5XI.ang_nf 8 (6 / 65) (816 / 4225) (by decide +kernel)

theorem row5XI_f0 : row5XI.ang 0 = π / 2 := by
  rw [row5XI_a0] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5XI_f2 : row5XI.ang 2 = π / 3 := by
  rw [row5XI_a2] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5XI_f5 : row5XI.ang 5 = π / 2 := by
  rw [row5XI_a5] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5XI_f6 : row5XI.ang 3 = π - 2 * row5XI.ang 6 := by
  rw [row5XI_a3, row5XI_a6] <;> exact arccos_dbl_of (by decide +kernel)

theorem row5XI_f7 : row5XI.ang 7 = π - row5XI.ang 4 := by
  rw [row5XI_a7, row5XI_a4] <;> exact arccos_supp_of (by decide +kernel)

theorem row5XI_f8 : row5XI.ang 8 = π - row5XI.ang 1 := by
  rw [row5XI_a8, row5XI_a1] <;> exact arccos_supp_of (by decide +kernel)

theorem row5XI_cL0 : row5XI.holds (true, 0) := by
  show row5XI.len 0 = ((row5XI.len 0 + row5XI.len 5) - row5XI.len 5)
  rw [row5XI_l0, row5XI_l5] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XI_cL1 : row5XI.holds (true, 1) := by
  show row5XI.len 1 = row5XI.len 1
  rw [row5XI_l1] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XI_cL2 : row5XI.holds (true, 2) := by
  show row5XI.len 2 = (((1 / 2 : ℚ) : ℝ) * (((3 : ℚ) : ℝ) * (((2 / 3 : ℚ) : ℝ) * row5XI.len 2)))
  rw [row5XI_l2] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XI_cL3 : row5XI.holds (true, 3) := by
  show row5XI.len 3 = (((1 / 2 : ℚ) : ℝ) * row5XI.len 6)
  rw [row5XI_l3, row5XI_l6] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XI_cL4 : row5XI.holds (true, 4) := by
  show row5XI.len 4 = row5XI.len 4
  rw [row5XI_l4] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XI_cL5 : row5XI.holds (true, 5) := by
  show row5XI.len 5 = row5XI.len 5
  rw [row5XI_l5] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XI_cL6 : row5XI.holds (true, 6) := by
  show row5XI.len 6 = row5XI.len 6
  rw [row5XI_l6] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XI_cL7 : row5XI.holds (true, 7) := by
  show row5XI.len 7 = row5XI.len 4
  rw [row5XI_l4, row5XI_l7] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XI_cL8 : row5XI.holds (true, 8) := by
  show row5XI.len 8 = row5XI.len 1
  rw [row5XI_l1, row5XI_l8] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XI_cA0 : row5XI.holds (false, 0) := by
  show row5XI.ang 0 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5XI_f0, row5XI_f2, row5XI_f5, row5XI_f6, row5XI_f7, row5XI_f8]

theorem row5XI_cA1 : row5XI.holds (false, 1) := by
  show row5XI.ang 1 = row5XI.ang 1
  (try push_cast)
  linarith [row5XI_f0, row5XI_f2, row5XI_f5, row5XI_f6, row5XI_f7, row5XI_f8]

theorem row5XI_cA2 : row5XI.holds (false, 2) := by
  show row5XI.ang 2 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5XI_f0, row5XI_f2, row5XI_f5, row5XI_f6, row5XI_f7, row5XI_f8]

theorem row5XI_cA3 : row5XI.holds (false, 3) := by
  show row5XI.ang 3 = (((1 : ℚ) : ℝ) * π - (((2 : ℚ) : ℝ) * row5XI.ang 6))
  (try push_cast)
  linarith [row5XI_f0, row5XI_f2, row5XI_f5, row5XI_f6, row5XI_f7, row5XI_f8]

theorem row5XI_cA4 : row5XI.holds (false, 4) := by
  show row5XI.ang 4 = row5XI.ang 4
  (try push_cast)
  linarith [row5XI_f0, row5XI_f2, row5XI_f5, row5XI_f6, row5XI_f7, row5XI_f8]

theorem row5XI_cA5 : row5XI.holds (false, 5) := by
  show row5XI.ang 5 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5XI_f0, row5XI_f2, row5XI_f5, row5XI_f6, row5XI_f7, row5XI_f8]

theorem row5XI_cA6 : row5XI.holds (false, 6) := by
  show row5XI.ang 6 = row5XI.ang 6
  (try push_cast)
  linarith [row5XI_f0, row5XI_f2, row5XI_f5, row5XI_f6, row5XI_f7, row5XI_f8]

theorem row5XI_cA7 : row5XI.holds (false, 7) := by
  show row5XI.ang 7 = (((1 : ℚ) : ℝ) * π - row5XI.ang 4)
  (try push_cast)
  linarith [row5XI_f0, row5XI_f2, row5XI_f5, row5XI_f6, row5XI_f7, row5XI_f8]

theorem row5XI_cA8 : row5XI.holds (false, 8) := by
  show row5XI.ang 8 = (((1 : ℚ) : ℝ) * π - row5XI.ang 1)
  (try push_cast)
  linarith [row5XI_f0, row5XI_f2, row5XI_f5, row5XI_f6, row5XI_f7, row5XI_f8]

theorem row5XI_cells : ∀ c ∈ row5XI.cells, (row5XI.holds c ↔ (row5XI.sym, c) ∉ goldbergDisagreements) := by
  intro c hc
  rw [show row5XI.cells = [(true, 0), (true, 1), (true, 2), (true, 3), (true, 4), (true, 5), (true, 6), (true, 7), (true, 8), (false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 5), (false, 6), (false, 7), (false, 8)] by decide] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true row5XI_cL0 (by decide)
  · exact iff_of_true row5XI_cL1 (by decide)
  · exact iff_of_true row5XI_cL2 (by decide)
  · exact iff_of_true row5XI_cL3 (by decide)
  · exact iff_of_true row5XI_cL4 (by decide)
  · exact iff_of_true row5XI_cL5 (by decide)
  · exact iff_of_true row5XI_cL6 (by decide)
  · exact iff_of_true row5XI_cL7 (by decide)
  · exact iff_of_true row5XI_cL8 (by decide)
  · exact iff_of_true row5XI_cA0 (by decide)
  · exact iff_of_true row5XI_cA1 (by decide)
  · exact iff_of_true row5XI_cA2 (by decide)
  · exact iff_of_true row5XI_cA3 (by decide)
  · exact iff_of_true row5XI_cA4 (by decide)
  · exact iff_of_true row5XI_cA5 (by decide)
  · exact iff_of_true row5XI_cA6 (by decide)
  · exact iff_of_true row5XI_cA7 (by decide)
  · exact iff_of_true row5XI_cA8 (by decide)

theorem row5XI_sum : row5XI.angleSum = row5XI.trueSum.eval row5XI.adefs row5XI.ang := by
  show row5XI.ang 0 + (row5XI.ang 1 + (row5XI.ang 2 + (row5XI.ang 3 + (row5XI.ang 4 + (row5XI.ang 5 + (row5XI.ang 6 + (row5XI.ang 7 + (row5XI.ang 8 + (0))))))))) = (((13 / 3 : ℚ) : ℝ) * π - row5XI.ang 6)
  push_cast
  linarith [row5XI_f0, row5XI_f2, row5XI_f5, row5XI_f6, row5XI_f7, row5XI_f8]

theorem row5XI_psum : (row5XI.angleSum = row5XI.printedSum.eval row5XI.adefs row5XI.ang ↔ row5XI.sym ≠ "5-VIII-0") := by
  refine iff_of_true ?_ (by decide)
  show row5XI.ang 0 + (row5XI.ang 1 + (row5XI.ang 2 + (row5XI.ang 3 + (row5XI.ang 4 + (row5XI.ang 5 + (row5XI.ang 6 + (row5XI.ang 7 + (row5XI.ang 8 + (0))))))))) = (((13 / 3 : ℚ) : ℝ) * π - row5XI.ang 6)
  push_cast
  linarith [row5XI_f0, row5XI_f2, row5XI_f5, row5XI_f6, row5XI_f7, row5XI_f8]

theorem row5XI_rowsum : (row5XI.rowSum = row5XI.printedSum.eval row5XI.adefs row5XI.ang ↔ row5XI.sym ∉ ["5-I", "5-VIII-0"]) := by
  refine iff_of_true ?_ (by decide)
  show ((1 / 2 : ℚ) : ℝ) * π + (row5XI.ang 1 + (((1 / 3 : ℚ) : ℝ) * π + ((((1 : ℚ) : ℝ) * π - (((2 : ℚ) : ℝ) * row5XI.ang 6)) + (row5XI.ang 4 + (((1 / 2 : ℚ) : ℝ) * π + (row5XI.ang 6 + ((((1 : ℚ) : ℝ) * π - row5XI.ang 4) + ((((1 : ℚ) : ℝ) * π - row5XI.ang 1) + (0))))))))) = (((13 / 3 : ℚ) : ℝ) * π - row5XI.ang 6)
  push_cast
  linarith [row5XI_f0, row5XI_f2, row5XI_f5, row5XI_f6, row5XI_f7, row5XI_f8]

theorem row5XI_link : convexHull ℝ row5XI.cornerSet = row5XI.piece := by
  have h0 : framePt true ![0, 0, 0] = !₂[0, 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h1 : framePt true ![0, (2 / 3), (2 / 3)] = !₂[(1 - (1 / 3)) / 2, (1 - (1 / 3)) * √3 / 2, 2 * (1 / 2) * (1 - (1 / 3))] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h2 : framePt true ![0, 0, (3 / 4)] = !₂[0, 0, 3 * (1 / 2) / 2] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h3 : framePt true ![1, 0, (1 / 2)] = !₂[1, 0, (1 / 2)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h4 : framePt true ![(1 / 2), (1 / 2), (3 / 4)] = !₂[3 / 4, √3 / 4, 3 * (1 / 2) / 2] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h5 : framePt true ![(2 / 3), 0, (5 / 6)] = !₂[1 - (1 / 3), 0, (1 / 2) + 2 * (1 / 2) * (1 / 3)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  show convexHull ℝ {z | ∃ v ∈ [![0, 0, 0], ![0, (2 / 3), (2 / 3)], ![0, 0, (3 / 4)], ![1, 0, (1 / 2)], ![(1 / 2), (1 / 2), (3 / 4)], ![(2 / 3), 0, (5 / 6)]], z = framePt true v} = goldberg5XI (1 / 2) (1 / 3)
  unfold goldberg5XI
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, h0, h1, h2, h3, h4, h5]
  all_goals tauto

theorem row5XI_edges : ∀ e < row5XI.angs.length, row5XI.isEdge e = true → IsEdgeOf (convexHull ℝ row5XI.cornerSet)
    (row5XI.pt (row5XI.edge e).1) (row5XI.pt (row5XI.edge e).2.1) (row5XI.pt (row5XI.edge e).2.2.1) (row5XI.pt (row5XI.edge e).2.2.2) := by
  intro e hlt he
  have hl : row5XI.angs.length = 9 := rfl
  rw [hl] at hlt
  interval_cases e
  · exact row5XI.isEdgeOf_of 0 (by decide +kernel)
  · exact row5XI.isEdgeOf_of 1 (by decide +kernel)
  · exact row5XI.isEdgeOf_of 2 (by decide +kernel)
  · exact row5XI.isEdgeOf_of 3 (by decide +kernel)
  · exact row5XI.isEdgeOf_of 4 (by decide +kernel)
  · exact row5XI.isEdgeOf_of 5 (by decide +kernel)
  · exact row5XI.isEdgeOf_of 6 (by decide +kernel)
  · exact row5XI.isEdgeOf_of 7 (by decide +kernel)
  · exact row5XI.isEdgeOf_of 8 (by decide +kernel)

/-! ### 5-XII -/


theorem row5XII_l0 : row5XII.len 0 = ((1 / 2 : ℚ) : ℝ) * √((5 : ℚ) : ℝ) := row5XII.len_nf 0 (1 / 2) 5 (by decide +kernel)

theorem row5XII_l1 : row5XII.len 1 = ((1 / 2 : ℚ) : ℝ) * √((5 : ℚ) : ℝ) := row5XII.len_nf 1 (1 / 2) 5 (by decide +kernel)

theorem row5XII_l2 : row5XII.len 2 = ((1 : ℚ) : ℝ) * √((2 : ℚ) : ℝ) := row5XII.len_nf 2 1 2 (by decide +kernel)

theorem row5XII_l3 : row5XII.len 3 = ((1 : ℚ) : ℝ) * √((2 : ℚ) : ℝ) := row5XII.len_nf 3 1 2 (by decide +kernel)

theorem row5XII_l4 : row5XII.len 4 = ((1 / 2 : ℚ) : ℝ) * √((5 : ℚ) : ℝ) := row5XII.len_nf 4 (1 / 2) 5 (by decide +kernel)

theorem row5XII_l5 : row5XII.len 5 = ((1 / 2 : ℚ) : ℝ) * √((5 : ℚ) : ℝ) := row5XII.len_nf 5 (1 / 2) 5 (by decide +kernel)

theorem row5XII_l6 : row5XII.len 6 = ((5 / 2 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5XII.len_nf 6 (5 / 2) 1 (by decide +kernel)

theorem row5XII_l7 : row5XII.len 7 = ((1 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5XII.len_nf 7 1 1 (by decide +kernel)

theorem row5XII_l8 : row5XII.len 8 = ((1 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5XII.len_nf 8 1 1 (by decide +kernel)

theorem row5XII_a0 : row5XII.ang 0 = arccos (((3 / 2 : ℚ) : ℝ) / √((6 : ℚ) : ℝ)) :=
  row5XII.ang_nf 0 (3 / 2) 6 (by decide +kernel)

theorem row5XII_a1 : row5XII.ang 1 = arccos (((-3 / 5 : ℚ) : ℝ) / √((24 / 25 : ℚ) : ℝ)) :=
  row5XII.ang_nf 1 (-3 / 5) (24 / 25) (by decide +kernel)

theorem row5XII_a2 : row5XII.ang 2 = arccos (((0 : ℚ) : ℝ) / √((75 / 32 : ℚ) : ℝ)) :=
  row5XII.ang_nf 2 0 (75 / 32) (by decide +kernel)

theorem row5XII_a3 : row5XII.ang 3 = arccos (((0 : ℚ) : ℝ) / √((75 / 32 : ℚ) : ℝ)) :=
  row5XII.ang_nf 3 0 (75 / 32) (by decide +kernel)

theorem row5XII_a4 : row5XII.ang 4 = arccos (((-3 / 5 : ℚ) : ℝ) / √((24 / 25 : ℚ) : ℝ)) :=
  row5XII.ang_nf 4 (-3 / 5) (24 / 25) (by decide +kernel)

theorem row5XII_a5 : row5XII.ang 5 = arccos (((3 / 2 : ℚ) : ℝ) / √((6 : ℚ) : ℝ)) :=
  row5XII.ang_nf 5 (3 / 2) 6 (by decide +kernel)

theorem row5XII_a6 : row5XII.ang 6 = arccos (((1 / 2 : ℚ) : ℝ) / √((1 : ℚ) : ℝ)) :=
  row5XII.ang_nf 6 (1 / 2) 1 (by decide +kernel)

theorem row5XII_a7 : row5XII.ang 7 = arccos (((1 / 2 : ℚ) : ℝ) / √((1 : ℚ) : ℝ)) :=
  row5XII.ang_nf 7 (1 / 2) 1 (by decide +kernel)

theorem row5XII_a8 : row5XII.ang 8 = arccos (((1 / 2 : ℚ) : ℝ) / √((1 : ℚ) : ℝ)) :=
  row5XII.ang_nf 8 (1 / 2) 1 (by decide +kernel)

theorem row5XII_f1 : row5XII.ang 1 = π - row5XII.ang 0 := by
  rw [row5XII_a1, row5XII_a0] <;> exact arccos_supp_of (by decide +kernel)

theorem row5XII_f2 : row5XII.ang 2 = π / 2 := by
  rw [row5XII_a2] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5XII_f3 : row5XII.ang 3 = π / 2 := by
  rw [row5XII_a3] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5XII_f4 : row5XII.ang 4 = π - row5XII.ang 0 := by
  rw [row5XII_a4, row5XII_a0] <;> exact arccos_supp_of (by decide +kernel)

theorem row5XII_f5 : row5XII.ang 5 = row5XII.ang 0 := by
  rw [row5XII_a5, row5XII_a0] <;> exact arccos_eq_of (by decide +kernel)

theorem row5XII_f6 : row5XII.ang 6 = π / 3 := by
  rw [row5XII_a6] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5XII_f7 : row5XII.ang 7 = π / 3 := by
  rw [row5XII_a7] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5XII_f8 : row5XII.ang 8 = π / 3 := by
  rw [row5XII_a8] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5XII_cL0 : row5XII.holds (true, 0) := by
  show row5XII.len 0 = row5XII.len 0
  rw [row5XII_l0] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XII_cL1 : row5XII.holds (true, 1) := by
  show row5XII.len 1 = row5XII.len 0
  rw [row5XII_l0, row5XII_l1] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XII_cL2 : row5XII.holds (true, 2) := by
  show row5XII.len 2 = row5XII.len 2
  rw [row5XII_l2] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XII_nL3 : ¬ row5XII.holds (true, 3) := by
  show row5XII.len 3 ≠ row5XII.len 0
  rw [row5XII_l0, row5XII_l3]
  push_cast
  apply ne_of_sq_ne (by positivity) (by positivity)
  norm_num [mul_pow, div_pow]

theorem row5XII_nL4 : ¬ row5XII.holds (true, 4) := by
  show row5XII.len 4 ≠ row5XII.len 2
  rw [row5XII_l2, row5XII_l4]
  push_cast
  apply ne_of_sq_ne (by positivity) (by positivity)
  norm_num [mul_pow, div_pow]

theorem row5XII_cL5 : row5XII.holds (true, 5) := by
  show row5XII.len 5 = row5XII.len 0
  rw [row5XII_l0, row5XII_l5] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XII_cL6 : row5XII.holds (true, 6) := by
  show row5XII.len 6 = ((((3 : ℚ) : ℝ) * ((((1 / 3 : ℚ) : ℝ) * row5XII.len 6) - (((1 / 3 : ℚ) : ℝ) * row5XII.len 7))) + row5XII.len 7)
  rw [row5XII_l6, row5XII_l7] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XII_cL7 : row5XII.holds (true, 7) := by
  show row5XII.len 7 = row5XII.len 7
  rw [row5XII_l7] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XII_cL8 : row5XII.holds (true, 8) := by
  show row5XII.len 8 = row5XII.len 7
  rw [row5XII_l7, row5XII_l8] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XII_cA0 : row5XII.holds (false, 0) := by
  show row5XII.ang 0 = row5XII.ang 0
  (try push_cast)
  linarith [row5XII_f1, row5XII_f2, row5XII_f3, row5XII_f4, row5XII_f5, row5XII_f6, row5XII_f7, row5XII_f8]

theorem row5XII_cA1 : row5XII.holds (false, 1) := by
  show row5XII.ang 1 = (((1 : ℚ) : ℝ) * π - row5XII.ang 0)
  (try push_cast)
  linarith [row5XII_f1, row5XII_f2, row5XII_f3, row5XII_f4, row5XII_f5, row5XII_f6, row5XII_f7, row5XII_f8]

theorem row5XII_cA2 : row5XII.holds (false, 2) := by
  show row5XII.ang 2 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5XII_f1, row5XII_f2, row5XII_f3, row5XII_f4, row5XII_f5, row5XII_f6, row5XII_f7, row5XII_f8]

theorem row5XII_cA3 : row5XII.holds (false, 3) := by
  show row5XII.ang 3 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5XII_f1, row5XII_f2, row5XII_f3, row5XII_f4, row5XII_f5, row5XII_f6, row5XII_f7, row5XII_f8]

theorem row5XII_cA4 : row5XII.holds (false, 4) := by
  show row5XII.ang 4 = (((1 : ℚ) : ℝ) * π - row5XII.ang 0)
  (try push_cast)
  linarith [row5XII_f1, row5XII_f2, row5XII_f3, row5XII_f4, row5XII_f5, row5XII_f6, row5XII_f7, row5XII_f8]

theorem row5XII_cA5 : row5XII.holds (false, 5) := by
  show row5XII.ang 5 = row5XII.ang 0
  (try push_cast)
  linarith [row5XII_f1, row5XII_f2, row5XII_f3, row5XII_f4, row5XII_f5, row5XII_f6, row5XII_f7, row5XII_f8]

theorem row5XII_cA6 : row5XII.holds (false, 6) := by
  show row5XII.ang 6 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5XII_f1, row5XII_f2, row5XII_f3, row5XII_f4, row5XII_f5, row5XII_f6, row5XII_f7, row5XII_f8]

theorem row5XII_cA7 : row5XII.holds (false, 7) := by
  show row5XII.ang 7 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5XII_f1, row5XII_f2, row5XII_f3, row5XII_f4, row5XII_f5, row5XII_f6, row5XII_f7, row5XII_f8]

theorem row5XII_cA8 : row5XII.holds (false, 8) := by
  show row5XII.ang 8 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5XII_f1, row5XII_f2, row5XII_f3, row5XII_f4, row5XII_f5, row5XII_f6, row5XII_f7, row5XII_f8]

theorem row5XII_cells : ∀ c ∈ row5XII.cells, (row5XII.holds c ↔ (row5XII.sym, c) ∉ goldbergDisagreements) := by
  intro c hc
  rw [show row5XII.cells = [(true, 0), (true, 1), (true, 2), (true, 3), (true, 4), (true, 5), (true, 6), (true, 7), (true, 8), (false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 5), (false, 6), (false, 7), (false, 8)] by decide] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true row5XII_cL0 (by decide)
  · exact iff_of_true row5XII_cL1 (by decide)
  · exact iff_of_true row5XII_cL2 (by decide)
  · exact iff_of_false row5XII_nL3 (by decide)
  · exact iff_of_false row5XII_nL4 (by decide)
  · exact iff_of_true row5XII_cL5 (by decide)
  · exact iff_of_true row5XII_cL6 (by decide)
  · exact iff_of_true row5XII_cL7 (by decide)
  · exact iff_of_true row5XII_cL8 (by decide)
  · exact iff_of_true row5XII_cA0 (by decide)
  · exact iff_of_true row5XII_cA1 (by decide)
  · exact iff_of_true row5XII_cA2 (by decide)
  · exact iff_of_true row5XII_cA3 (by decide)
  · exact iff_of_true row5XII_cA4 (by decide)
  · exact iff_of_true row5XII_cA5 (by decide)
  · exact iff_of_true row5XII_cA6 (by decide)
  · exact iff_of_true row5XII_cA7 (by decide)
  · exact iff_of_true row5XII_cA8 (by decide)

theorem row5XII_sum : row5XII.angleSum = row5XII.trueSum.eval row5XII.adefs row5XII.ang := by
  show row5XII.ang 0 + (row5XII.ang 1 + (row5XII.ang 2 + (row5XII.ang 3 + (row5XII.ang 4 + (row5XII.ang 5 + (row5XII.ang 6 + (row5XII.ang 7 + (row5XII.ang 8 + (0))))))))) = ((4 : ℚ) : ℝ) * π
  push_cast
  linarith [row5XII_f1, row5XII_f2, row5XII_f3, row5XII_f4, row5XII_f5, row5XII_f6, row5XII_f7, row5XII_f8]

theorem row5XII_psum : (row5XII.angleSum = row5XII.printedSum.eval row5XII.adefs row5XII.ang ↔ row5XII.sym ≠ "5-VIII-0") := by
  refine iff_of_true ?_ (by decide)
  show row5XII.ang 0 + (row5XII.ang 1 + (row5XII.ang 2 + (row5XII.ang 3 + (row5XII.ang 4 + (row5XII.ang 5 + (row5XII.ang 6 + (row5XII.ang 7 + (row5XII.ang 8 + (0))))))))) = ((4 : ℚ) : ℝ) * π
  push_cast
  linarith [row5XII_f1, row5XII_f2, row5XII_f3, row5XII_f4, row5XII_f5, row5XII_f6, row5XII_f7, row5XII_f8]

theorem row5XII_rowsum : (row5XII.rowSum = row5XII.printedSum.eval row5XII.adefs row5XII.ang ↔ row5XII.sym ∉ ["5-I", "5-VIII-0"]) := by
  refine iff_of_true ?_ (by decide)
  show row5XII.ang 0 + ((((1 : ℚ) : ℝ) * π - row5XII.ang 0) + (((1 / 2 : ℚ) : ℝ) * π + (((1 / 2 : ℚ) : ℝ) * π + ((((1 : ℚ) : ℝ) * π - row5XII.ang 0) + (row5XII.ang 0 + (((1 / 3 : ℚ) : ℝ) * π + (((1 / 3 : ℚ) : ℝ) * π + (((1 / 3 : ℚ) : ℝ) * π + (0))))))))) = ((4 : ℚ) : ℝ) * π
  push_cast
  linarith [row5XII_f1, row5XII_f2, row5XII_f3, row5XII_f4, row5XII_f5, row5XII_f6, row5XII_f7, row5XII_f8]

theorem row5XII_link : convexHull ℝ row5XII.cornerSet = row5XII.piece := by
  have h0 : framePt true ![0, 0, 0] = !₂[0, 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h1 : framePt true ![1, 0, (1 / 2)] = !₂[1, 0, (1 / 2)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h2 : framePt true ![0, 1, 1] = !₂[1 / 2, √3 / 2, 2 * (1 / 2)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h3 : framePt true ![0, 0, (5 / 2)] = !₂[0, 0, 3 * (1 / 2) + (1)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h4 : framePt true ![1, 0, (3 / 2)] = !₂[1, 0, (1 / 2) + (1)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h5 : framePt true ![0, 1, 2] = !₂[1 / 2, √3 / 2, 2 * (1 / 2) + (1)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  show convexHull ℝ {z | ∃ v ∈ [![0, 0, 0], ![1, 0, (1 / 2)], ![0, 1, 1], ![0, 0, (5 / 2)], ![1, 0, (3 / 2)], ![0, 1, 2]], z = framePt true v} = goldberg5XII (1 / 2) 1
  unfold goldberg5XII
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, h0, h1, h2, h3, h4, h5]
  all_goals tauto

theorem row5XII_edges : ∀ e < row5XII.angs.length, row5XII.isEdge e = true → IsEdgeOf (convexHull ℝ row5XII.cornerSet)
    (row5XII.pt (row5XII.edge e).1) (row5XII.pt (row5XII.edge e).2.1) (row5XII.pt (row5XII.edge e).2.2.1) (row5XII.pt (row5XII.edge e).2.2.2) := by
  intro e hlt he
  have hl : row5XII.angs.length = 9 := rfl
  rw [hl] at hlt
  interval_cases e
  · exact row5XII.isEdgeOf_of 0 (by decide +kernel)
  · exact row5XII.isEdgeOf_of 1 (by decide +kernel)
  · exact row5XII.isEdgeOf_of 2 (by decide +kernel)
  · exact row5XII.isEdgeOf_of 3 (by decide +kernel)
  · exact row5XII.isEdgeOf_of 4 (by decide +kernel)
  · exact row5XII.isEdgeOf_of 5 (by decide +kernel)
  · exact row5XII.isEdgeOf_of 6 (by decide +kernel)
  · exact row5XII.isEdgeOf_of 7 (by decide +kernel)
  · exact row5XII.isEdgeOf_of 8 (by decide +kernel)

/-! ### 5-XIII-1 -/


theorem row5XIII1_l0 : row5XIII1.len 0 = ((1 / 2 : ℚ) : ℝ) * √((5 : ℚ) : ℝ) := row5XIII1.len_nf 0 (1 / 2) 5 (by decide +kernel)

theorem row5XIII1_l1 : row5XIII1.len 1 = ((1 / 2 : ℚ) : ℝ) * √((5 : ℚ) : ℝ) := row5XIII1.len_nf 1 (1 / 2) 5 (by decide +kernel)

theorem row5XIII1_l2 : row5XIII1.len 2 = ((1 : ℚ) : ℝ) * √((2 : ℚ) : ℝ) := row5XIII1.len_nf 2 1 2 (by decide +kernel)

theorem row5XIII1_l3 : row5XIII1.len 3 = ((1 / 12 : ℚ) : ℝ) * √((145 : ℚ) : ℝ) := row5XIII1.len_nf 3 (1 / 12) 145 (by decide +kernel)

theorem row5XIII1_l4 : row5XIII1.len 4 = ((1 / 6 : ℚ) : ℝ) * √((37 : ℚ) : ℝ) := row5XIII1.len_nf 4 (1 / 6) 37 (by decide +kernel)

theorem row5XIII1_l5 : row5XIII1.len 5 = ((1 / 12 : ℚ) : ℝ) * √((145 : ℚ) : ℝ) := row5XIII1.len_nf 5 (1 / 12) 145 (by decide +kernel)

theorem row5XIII1_l6 : row5XIII1.len 6 = ((5 / 4 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5XIII1.len_nf 6 (5 / 4) 1 (by decide +kernel)

theorem row5XIII1_l7 : row5XIII1.len 7 = ((2 / 3 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5XIII1.len_nf 7 (2 / 3) 1 (by decide +kernel)

theorem row5XIII1_l8 : row5XIII1.len 8 = ((1 / 3 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5XIII1.len_nf 8 (1 / 3) 1 (by decide +kernel)

theorem row5XIII1_a0 : row5XIII1.ang 0 = arccos (((3 / 4 : ℚ) : ℝ) / √((3 / 2 : ℚ) : ℝ)) :=
  row5XIII1.ang_nf 0 (3 / 4) (3 / 2) (by decide +kernel)

theorem row5XIII1_a1 : row5XIII1.ang 1 = arccos (((-2 / 5 : ℚ) : ℝ) / √((32 / 75 : ℚ) : ℝ)) :=
  row5XIII1.ang_nf 1 (-2 / 5) (32 / 75) (by decide +kernel)

theorem row5XIII1_a2 : row5XIII1.ang 2 = arccos (((0 : ℚ) : ℝ) / √((75 / 128 : ℚ) : ℝ)) :=
  row5XIII1.ang_nf 2 0 (75 / 128) (by decide +kernel)

theorem row5XIII1_a3 : row5XIII1.ang 3 = arccos (((-9 / 58 : ℚ) : ℝ) / √((999 / 841 : ℚ) : ℝ)) :=
  row5XIII1.ang_nf 3 (-9 / 58) (999 / 841) (by decide +kernel)

theorem row5XIII1_a4 : row5XIII1.ang 4 = arccos (((0 : ℚ) : ℝ) / √((12 / 37 : ℚ) : ℝ)) :=
  row5XIII1.ang_nf 4 0 (12 / 37) (by decide +kernel)

theorem row5XIII1_a5 : row5XIII1.ang 5 = arccos (((9 / 58 : ℚ) : ℝ) / √((999 / 841 : ℚ) : ℝ)) :=
  row5XIII1.ang_nf 5 (9 / 58) (999 / 841) (by decide +kernel)

theorem row5XIII1_a6 : row5XIII1.ang 6 = arccos (((1 / 2 : ℚ) : ℝ) / √((1 : ℚ) : ℝ)) :=
  row5XIII1.ang_nf 6 (1 / 2) 1 (by decide +kernel)

theorem row5XIII1_a7 : row5XIII1.ang 7 = arccos (((1 / 2 : ℚ) : ℝ) / √((1 : ℚ) : ℝ)) :=
  row5XIII1.ang_nf 7 (1 / 2) 1 (by decide +kernel)

theorem row5XIII1_a8 : row5XIII1.ang 8 = arccos (((1 / 2 : ℚ) : ℝ) / √((1 : ℚ) : ℝ)) :=
  row5XIII1.ang_nf 8 (1 / 2) 1 (by decide +kernel)

theorem row5XIII1_f1 : row5XIII1.ang 1 = π - row5XIII1.ang 0 := by
  rw [row5XIII1_a1, row5XIII1_a0] <;> exact arccos_supp_of (by decide +kernel)

theorem row5XIII1_f2 : row5XIII1.ang 2 = π / 2 := by
  rw [row5XIII1_a2] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5XIII1_f4 : row5XIII1.ang 4 = π / 2 := by
  rw [row5XIII1_a4] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5XIII1_f5 : row5XIII1.ang 5 = π - row5XIII1.ang 3 := by
  rw [row5XIII1_a5, row5XIII1_a3] <;> exact arccos_supp_of (by decide +kernel)

theorem row5XIII1_f6 : row5XIII1.ang 6 = π / 3 := by
  rw [row5XIII1_a6] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5XIII1_f7 : row5XIII1.ang 7 = π / 3 := by
  rw [row5XIII1_a7] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5XIII1_f8 : row5XIII1.ang 8 = π / 3 := by
  rw [row5XIII1_a8] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5XIII1_cL0 : row5XIII1.holds (true, 0) := by
  show row5XIII1.len 0 = row5XIII1.len 0
  rw [row5XIII1_l0] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIII1_cL1 : row5XIII1.holds (true, 1) := by
  show row5XIII1.len 1 = row5XIII1.len 0
  rw [row5XIII1_l0, row5XIII1_l1] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIII1_cL2 : row5XIII1.holds (true, 2) := by
  show row5XIII1.len 2 = row5XIII1.len 2
  rw [row5XIII1_l2] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIII1_cL3 : row5XIII1.holds (true, 3) := by
  show row5XIII1.len 3 = row5XIII1.len 3
  rw [row5XIII1_l3] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIII1_cL4 : row5XIII1.holds (true, 4) := by
  show row5XIII1.len 4 = row5XIII1.len 4
  rw [row5XIII1_l4] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIII1_cL5 : row5XIII1.holds (true, 5) := by
  show row5XIII1.len 5 = row5XIII1.len 3
  rw [row5XIII1_l3, row5XIII1_l5] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIII1_cL6 : row5XIII1.holds (true, 6) := by
  show row5XIII1.len 6 = (((1 / 2 : ℚ) : ℝ) * ((((3 : ℚ) : ℝ) * (((((2 / 3 : ℚ) : ℝ) * row5XIII1.len 6) - (((1 / 3 : ℚ) : ℝ) * row5XIII1.len 7)) - (((1 / 3 : ℚ) : ℝ) * row5XIII1.len 8))) + (row5XIII1.len 7 + row5XIII1.len 8)))
  rw [row5XIII1_l6, row5XIII1_l7, row5XIII1_l8] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIII1_cL7 : row5XIII1.holds (true, 7) := by
  show row5XIII1.len 7 = ((row5XIII1.len 7 + row5XIII1.len 8) - row5XIII1.len 8)
  rw [row5XIII1_l7, row5XIII1_l8] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIII1_cL8 : row5XIII1.holds (true, 8) := by
  show row5XIII1.len 8 = row5XIII1.len 8
  rw [row5XIII1_l8] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIII1_cA0 : row5XIII1.holds (false, 0) := by
  show row5XIII1.ang 0 = row5XIII1.ang 0
  (try push_cast)
  linarith [row5XIII1_f1, row5XIII1_f2, row5XIII1_f4, row5XIII1_f5, row5XIII1_f6, row5XIII1_f7, row5XIII1_f8]

theorem row5XIII1_cA1 : row5XIII1.holds (false, 1) := by
  show row5XIII1.ang 1 = (((1 : ℚ) : ℝ) * π - row5XIII1.ang 0)
  (try push_cast)
  linarith [row5XIII1_f1, row5XIII1_f2, row5XIII1_f4, row5XIII1_f5, row5XIII1_f6, row5XIII1_f7, row5XIII1_f8]

theorem row5XIII1_cA2 : row5XIII1.holds (false, 2) := by
  show row5XIII1.ang 2 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5XIII1_f1, row5XIII1_f2, row5XIII1_f4, row5XIII1_f5, row5XIII1_f6, row5XIII1_f7, row5XIII1_f8]

theorem row5XIII1_cA3 : row5XIII1.holds (false, 3) := by
  show row5XIII1.ang 3 = row5XIII1.ang 3
  (try push_cast)
  linarith [row5XIII1_f1, row5XIII1_f2, row5XIII1_f4, row5XIII1_f5, row5XIII1_f6, row5XIII1_f7, row5XIII1_f8]

theorem row5XIII1_cA4 : row5XIII1.holds (false, 4) := by
  show row5XIII1.ang 4 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5XIII1_f1, row5XIII1_f2, row5XIII1_f4, row5XIII1_f5, row5XIII1_f6, row5XIII1_f7, row5XIII1_f8]

theorem row5XIII1_cA5 : row5XIII1.holds (false, 5) := by
  show row5XIII1.ang 5 = (((1 : ℚ) : ℝ) * π - row5XIII1.ang 3)
  (try push_cast)
  linarith [row5XIII1_f1, row5XIII1_f2, row5XIII1_f4, row5XIII1_f5, row5XIII1_f6, row5XIII1_f7, row5XIII1_f8]

theorem row5XIII1_cA6 : row5XIII1.holds (false, 6) := by
  show row5XIII1.ang 6 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5XIII1_f1, row5XIII1_f2, row5XIII1_f4, row5XIII1_f5, row5XIII1_f6, row5XIII1_f7, row5XIII1_f8]

theorem row5XIII1_cA7 : row5XIII1.holds (false, 7) := by
  show row5XIII1.ang 7 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5XIII1_f1, row5XIII1_f2, row5XIII1_f4, row5XIII1_f5, row5XIII1_f6, row5XIII1_f7, row5XIII1_f8]

theorem row5XIII1_cA8 : row5XIII1.holds (false, 8) := by
  show row5XIII1.ang 8 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5XIII1_f1, row5XIII1_f2, row5XIII1_f4, row5XIII1_f5, row5XIII1_f6, row5XIII1_f7, row5XIII1_f8]

theorem row5XIII1_cells : ∀ c ∈ row5XIII1.cells, (row5XIII1.holds c ↔ (row5XIII1.sym, c) ∉ goldbergDisagreements) := by
  intro c hc
  rw [show row5XIII1.cells = [(true, 0), (true, 1), (true, 2), (true, 3), (true, 4), (true, 5), (true, 6), (true, 7), (true, 8), (false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 5), (false, 6), (false, 7), (false, 8)] by decide] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true row5XIII1_cL0 (by decide)
  · exact iff_of_true row5XIII1_cL1 (by decide)
  · exact iff_of_true row5XIII1_cL2 (by decide)
  · exact iff_of_true row5XIII1_cL3 (by decide)
  · exact iff_of_true row5XIII1_cL4 (by decide)
  · exact iff_of_true row5XIII1_cL5 (by decide)
  · exact iff_of_true row5XIII1_cL6 (by decide)
  · exact iff_of_true row5XIII1_cL7 (by decide)
  · exact iff_of_true row5XIII1_cL8 (by decide)
  · exact iff_of_true row5XIII1_cA0 (by decide)
  · exact iff_of_true row5XIII1_cA1 (by decide)
  · exact iff_of_true row5XIII1_cA2 (by decide)
  · exact iff_of_true row5XIII1_cA3 (by decide)
  · exact iff_of_true row5XIII1_cA4 (by decide)
  · exact iff_of_true row5XIII1_cA5 (by decide)
  · exact iff_of_true row5XIII1_cA6 (by decide)
  · exact iff_of_true row5XIII1_cA7 (by decide)
  · exact iff_of_true row5XIII1_cA8 (by decide)

theorem row5XIII1_sum : row5XIII1.angleSum = row5XIII1.trueSum.eval row5XIII1.adefs row5XIII1.ang := by
  show row5XIII1.ang 0 + (row5XIII1.ang 1 + (row5XIII1.ang 2 + (row5XIII1.ang 3 + (row5XIII1.ang 4 + (row5XIII1.ang 5 + (row5XIII1.ang 6 + (row5XIII1.ang 7 + (row5XIII1.ang 8 + (0))))))))) = ((4 : ℚ) : ℝ) * π
  push_cast
  linarith [row5XIII1_f1, row5XIII1_f2, row5XIII1_f4, row5XIII1_f5, row5XIII1_f6, row5XIII1_f7, row5XIII1_f8]

theorem row5XIII1_psum : (row5XIII1.angleSum = row5XIII1.printedSum.eval row5XIII1.adefs row5XIII1.ang ↔ row5XIII1.sym ≠ "5-VIII-0") := by
  refine iff_of_true ?_ (by decide)
  show row5XIII1.ang 0 + (row5XIII1.ang 1 + (row5XIII1.ang 2 + (row5XIII1.ang 3 + (row5XIII1.ang 4 + (row5XIII1.ang 5 + (row5XIII1.ang 6 + (row5XIII1.ang 7 + (row5XIII1.ang 8 + (0))))))))) = ((4 : ℚ) : ℝ) * π
  push_cast
  linarith [row5XIII1_f1, row5XIII1_f2, row5XIII1_f4, row5XIII1_f5, row5XIII1_f6, row5XIII1_f7, row5XIII1_f8]

theorem row5XIII1_rowsum : (row5XIII1.rowSum = row5XIII1.printedSum.eval row5XIII1.adefs row5XIII1.ang ↔ row5XIII1.sym ∉ ["5-I", "5-VIII-0"]) := by
  refine iff_of_true ?_ (by decide)
  show row5XIII1.ang 0 + ((((1 : ℚ) : ℝ) * π - row5XIII1.ang 0) + (((1 / 2 : ℚ) : ℝ) * π + (row5XIII1.ang 3 + (((1 / 2 : ℚ) : ℝ) * π + ((((1 : ℚ) : ℝ) * π - row5XIII1.ang 3) + (((1 / 3 : ℚ) : ℝ) * π + (((1 / 3 : ℚ) : ℝ) * π + (((1 / 3 : ℚ) : ℝ) * π + (0))))))))) = ((4 : ℚ) : ℝ) * π
  push_cast
  linarith [row5XIII1_f1, row5XIII1_f2, row5XIII1_f4, row5XIII1_f5, row5XIII1_f6, row5XIII1_f7, row5XIII1_f8]

theorem row5XIII1_link : convexHull ℝ row5XIII1.cornerSet = row5XIII1.piece := by
  have h0 : framePt true ![0, 0, 0] = !₂[0, 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h1 : framePt true ![1, 0, (1 / 2)] = !₂[1, 0, (1 / 2)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h2 : framePt true ![0, 1, 1] = !₂[1 / 2, √3 / 2, 2 * (1 / 2)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h3 : framePt true ![0, 0, (5 / 4)] = !₂[0, 0, (3 * (1 / 2) + (1)) / 2] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h4 : framePt true ![1, 0, (7 / 6)] = !₂[1, 0, (1 / 2) + (1) - (1 / 3)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h5 : framePt true ![0, 1, (4 / 3)] = !₂[1 / 2, √3 / 2, 2 * (1 / 2) + (1 / 3)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  show convexHull ℝ {z | ∃ v ∈ [![0, 0, 0], ![1, 0, (1 / 2)], ![0, 1, 1], ![0, 0, (5 / 4)], ![1, 0, (7 / 6)], ![0, 1, (4 / 3)]], z = framePt true v} = goldberg5XIII1 (1 / 2) 1 (1 / 3)
  unfold goldberg5XIII1
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, h0, h1, h2, h3, h4, h5]
  all_goals tauto

theorem row5XIII1_edges : ∀ e < row5XIII1.angs.length, row5XIII1.isEdge e = true → IsEdgeOf (convexHull ℝ row5XIII1.cornerSet)
    (row5XIII1.pt (row5XIII1.edge e).1) (row5XIII1.pt (row5XIII1.edge e).2.1) (row5XIII1.pt (row5XIII1.edge e).2.2.1) (row5XIII1.pt (row5XIII1.edge e).2.2.2) := by
  intro e hlt he
  have hl : row5XIII1.angs.length = 9 := rfl
  rw [hl] at hlt
  interval_cases e
  · exact row5XIII1.isEdgeOf_of 0 (by decide +kernel)
  · exact row5XIII1.isEdgeOf_of 1 (by decide +kernel)
  · exact row5XIII1.isEdgeOf_of 2 (by decide +kernel)
  · exact row5XIII1.isEdgeOf_of 3 (by decide +kernel)
  · exact row5XIII1.isEdgeOf_of 4 (by decide +kernel)
  · exact row5XIII1.isEdgeOf_of 5 (by decide +kernel)
  · exact row5XIII1.isEdgeOf_of 6 (by decide +kernel)
  · exact row5XIII1.isEdgeOf_of 7 (by decide +kernel)
  · exact row5XIII1.isEdgeOf_of 8 (by decide +kernel)

/-! ### 5-XIII-0 -/


theorem row5XIII0_l0 : row5XIII0.len 0 = ((1 / 2 : ℚ) : ℝ) * √((5 : ℚ) : ℝ) := row5XIII0.len_nf 0 (1 / 2) 5 (by decide +kernel)

theorem row5XIII0_l1 : row5XIII0.len 1 = ((1 / 2 : ℚ) : ℝ) * √((5 : ℚ) : ℝ) := row5XIII0.len_nf 1 (1 / 2) 5 (by decide +kernel)

theorem row5XIII0_l2 : row5XIII0.len 2 = ((1 : ℚ) : ℝ) * √((2 : ℚ) : ℝ) := row5XIII0.len_nf 2 1 2 (by decide +kernel)

theorem row5XIII0_l3 : row5XIII0.len 3 = ((1 / 4 : ℚ) : ℝ) * √((17 : ℚ) : ℝ) := row5XIII0.len_nf 3 (1 / 4) 17 (by decide +kernel)

theorem row5XIII0_l4 : row5XIII0.len 4 = ((1 / 2 : ℚ) : ℝ) * √((5 : ℚ) : ℝ) := row5XIII0.len_nf 4 (1 / 2) 5 (by decide +kernel)

theorem row5XIII0_l5 : row5XIII0.len 5 = ((1 / 4 : ℚ) : ℝ) * √((17 : ℚ) : ℝ) := row5XIII0.len_nf 5 (1 / 4) 17 (by decide +kernel)

theorem row5XIII0_l6 : row5XIII0.len 6 = ((5 / 4 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5XIII0.len_nf 6 (5 / 4) 1 (by decide +kernel)

theorem row5XIII0_l7 : row5XIII0.len 7 = ((1 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5XIII0.len_nf 7 1 1 (by decide +kernel)

theorem row5XIII0_a0 : row5XIII0.ang 0 = arccos (((3 / 4 : ℚ) : ℝ) / √((3 / 2 : ℚ) : ℝ)) :=
  row5XIII0.ang_nf 0 (3 / 4) (3 / 2) (by decide +kernel)

theorem row5XIII0_a1 : row5XIII0.ang 1 = arccos (((-3 / 5 : ℚ) : ℝ) / √((24 / 25 : ℚ) : ℝ)) :=
  row5XIII0.ang_nf 1 (-3 / 5) (24 / 25) (by decide +kernel)

theorem row5XIII0_a2 : row5XIII0.ang 2 = arccos (((0 : ℚ) : ℝ) / √((75 / 128 : ℚ) : ℝ)) :=
  row5XIII0.ang_nf 2 0 (75 / 128) (by decide +kernel)

theorem row5XIII0_a3 : row5XIII0.ang 3 = arccos (((15 / 34 : ℚ) : ℝ) / √((375 / 289 : ℚ) : ℝ)) :=
  row5XIII0.ang_nf 3 (15 / 34) (375 / 289) (by decide +kernel)

theorem row5XIII0_a4 : row5XIII0.ang 4 = arccos (((0 : ℚ) : ℝ) / √((3 / 5 : ℚ) : ℝ)) :=
  row5XIII0.ang_nf 4 0 (3 / 5) (by decide +kernel)

theorem row5XIII0_a5 : row5XIII0.ang 5 = arccos (((-15 / 34 : ℚ) : ℝ) / √((375 / 289 : ℚ) : ℝ)) :=
  row5XIII0.ang_nf 5 (-15 / 34) (375 / 289) (by decide +kernel)

theorem row5XIII0_a6 : row5XIII0.ang 6 = arccos (((1 / 2 : ℚ) : ℝ) / √((1 : ℚ) : ℝ)) :=
  row5XIII0.ang_nf 6 (1 / 2) 1 (by decide +kernel)

theorem row5XIII0_a7 : row5XIII0.ang 7 = arccos (((1 / 2 : ℚ) : ℝ) / √((1 : ℚ) : ℝ)) :=
  row5XIII0.ang_nf 7 (1 / 2) 1 (by decide +kernel)

theorem row5XIII0_f1 : row5XIII0.ang 1 = π - row5XIII0.ang 0 := by
  rw [row5XIII0_a1, row5XIII0_a0] <;> exact arccos_supp_of (by decide +kernel)

theorem row5XIII0_f2 : row5XIII0.ang 2 = π / 2 := by
  rw [row5XIII0_a2] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5XIII0_f4 : row5XIII0.ang 4 = π / 2 := by
  rw [row5XIII0_a4] <;> exact arccos_pi_div_two_of (by decide +kernel)

theorem row5XIII0_f5 : row5XIII0.ang 5 = π - row5XIII0.ang 3 := by
  rw [row5XIII0_a5, row5XIII0_a3] <;> exact arccos_supp_of (by decide +kernel)

theorem row5XIII0_f6 : row5XIII0.ang 6 = π / 3 := by
  rw [row5XIII0_a6] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5XIII0_f7 : row5XIII0.ang 7 = π / 3 := by
  rw [row5XIII0_a7] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5XIII0_cL0 : row5XIII0.holds (true, 0) := by
  show row5XIII0.len 0 = row5XIII0.len 0
  rw [row5XIII0_l0] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIII0_cL1 : row5XIII0.holds (true, 1) := by
  show row5XIII0.len 1 = row5XIII0.len 0
  rw [row5XIII0_l0, row5XIII0_l1] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIII0_cL2 : row5XIII0.holds (true, 2) := by
  show row5XIII0.len 2 = row5XIII0.len 2
  rw [row5XIII0_l2] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIII0_cL3 : row5XIII0.holds (true, 3) := by
  show row5XIII0.len 3 = row5XIII0.len 3
  rw [row5XIII0_l3] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIII0_cL4 : row5XIII0.holds (true, 4) := by
  show row5XIII0.len 4 = row5XIII0.len 4
  rw [row5XIII0_l4] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIII0_cL5 : row5XIII0.holds (true, 5) := by
  show row5XIII0.len 5 = row5XIII0.len 3
  rw [row5XIII0_l3, row5XIII0_l5] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIII0_cL6 : row5XIII0.holds (true, 6) := by
  show row5XIII0.len 6 = (((1 / 2 : ℚ) : ℝ) * ((((3 : ℚ) : ℝ) * ((((2 / 3 : ℚ) : ℝ) * row5XIII0.len 6) - (((1 / 3 : ℚ) : ℝ) * row5XIII0.len 7))) + row5XIII0.len 7))
  rw [row5XIII0_l6, row5XIII0_l7] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIII0_cL7 : row5XIII0.holds (true, 7) := by
  show row5XIII0.len 7 = row5XIII0.len 7
  rw [row5XIII0_l7] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIII0_cL8 : row5XIII0.holds (true, 8) := by
  show row5XIII0.len 8 = ((0 : ℚ) : ℝ)
  rw [row5XIII0.len_eq, show row5XIII0.lenQ 8 = 0 by decide +kernel]; push_cast; simp

theorem row5XIII0_cA0 : row5XIII0.holds (false, 0) := by
  show row5XIII0.ang 0 = row5XIII0.ang 0
  (try push_cast)
  linarith [row5XIII0_f1, row5XIII0_f2, row5XIII0_f4, row5XIII0_f5, row5XIII0_f6, row5XIII0_f7]

theorem row5XIII0_cA1 : row5XIII0.holds (false, 1) := by
  show row5XIII0.ang 1 = (((1 : ℚ) : ℝ) * π - row5XIII0.ang 0)
  (try push_cast)
  linarith [row5XIII0_f1, row5XIII0_f2, row5XIII0_f4, row5XIII0_f5, row5XIII0_f6, row5XIII0_f7]

theorem row5XIII0_cA2 : row5XIII0.holds (false, 2) := by
  show row5XIII0.ang 2 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5XIII0_f1, row5XIII0_f2, row5XIII0_f4, row5XIII0_f5, row5XIII0_f6, row5XIII0_f7]

theorem row5XIII0_cA3 : row5XIII0.holds (false, 3) := by
  show row5XIII0.ang 3 = row5XIII0.ang 3
  (try push_cast)
  linarith [row5XIII0_f1, row5XIII0_f2, row5XIII0_f4, row5XIII0_f5, row5XIII0_f6, row5XIII0_f7]

theorem row5XIII0_cA4 : row5XIII0.holds (false, 4) := by
  show row5XIII0.ang 4 = ((1 / 2 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5XIII0_f1, row5XIII0_f2, row5XIII0_f4, row5XIII0_f5, row5XIII0_f6, row5XIII0_f7]

theorem row5XIII0_cA5 : row5XIII0.holds (false, 5) := by
  show row5XIII0.ang 5 = (((1 : ℚ) : ℝ) * π - row5XIII0.ang 3)
  (try push_cast)
  linarith [row5XIII0_f1, row5XIII0_f2, row5XIII0_f4, row5XIII0_f5, row5XIII0_f6, row5XIII0_f7]

theorem row5XIII0_cA6 : row5XIII0.holds (false, 6) := by
  show row5XIII0.ang 6 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5XIII0_f1, row5XIII0_f2, row5XIII0_f4, row5XIII0_f5, row5XIII0_f6, row5XIII0_f7]

theorem row5XIII0_cA7 : row5XIII0.holds (false, 7) := by
  show row5XIII0.ang 7 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5XIII0_f1, row5XIII0_f2, row5XIII0_f4, row5XIII0_f5, row5XIII0_f6, row5XIII0_f7]

theorem row5XIII0_cA8 : row5XIII0.holds (false, 8) := rfl

theorem row5XIII0_cells : ∀ c ∈ row5XIII0.cells, (row5XIII0.holds c ↔ (row5XIII0.sym, c) ∉ goldbergDisagreements) := by
  intro c hc
  rw [show row5XIII0.cells = [(true, 0), (true, 1), (true, 2), (true, 3), (true, 4), (true, 5), (true, 6), (true, 7), (true, 8), (false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 5), (false, 6), (false, 7), (false, 8)] by decide] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true row5XIII0_cL0 (by decide)
  · exact iff_of_true row5XIII0_cL1 (by decide)
  · exact iff_of_true row5XIII0_cL2 (by decide)
  · exact iff_of_true row5XIII0_cL3 (by decide)
  · exact iff_of_true row5XIII0_cL4 (by decide)
  · exact iff_of_true row5XIII0_cL5 (by decide)
  · exact iff_of_true row5XIII0_cL6 (by decide)
  · exact iff_of_true row5XIII0_cL7 (by decide)
  · exact iff_of_true row5XIII0_cL8 (by decide)
  · exact iff_of_true row5XIII0_cA0 (by decide)
  · exact iff_of_true row5XIII0_cA1 (by decide)
  · exact iff_of_true row5XIII0_cA2 (by decide)
  · exact iff_of_true row5XIII0_cA3 (by decide)
  · exact iff_of_true row5XIII0_cA4 (by decide)
  · exact iff_of_true row5XIII0_cA5 (by decide)
  · exact iff_of_true row5XIII0_cA6 (by decide)
  · exact iff_of_true row5XIII0_cA7 (by decide)
  · exact iff_of_true row5XIII0_cA8 (by decide)

theorem row5XIII0_sum : row5XIII0.angleSum = row5XIII0.trueSum.eval row5XIII0.adefs row5XIII0.ang := by
  show row5XIII0.ang 0 + (row5XIII0.ang 1 + (row5XIII0.ang 2 + (row5XIII0.ang 3 + (row5XIII0.ang 4 + (row5XIII0.ang 5 + (row5XIII0.ang 6 + (row5XIII0.ang 7 + (0)))))))) = ((11 / 3 : ℚ) : ℝ) * π
  push_cast
  linarith [row5XIII0_f1, row5XIII0_f2, row5XIII0_f4, row5XIII0_f5, row5XIII0_f6, row5XIII0_f7]

theorem row5XIII0_psum : (row5XIII0.angleSum = row5XIII0.printedSum.eval row5XIII0.adefs row5XIII0.ang ↔ row5XIII0.sym ≠ "5-VIII-0") := by
  refine iff_of_true ?_ (by decide)
  show row5XIII0.ang 0 + (row5XIII0.ang 1 + (row5XIII0.ang 2 + (row5XIII0.ang 3 + (row5XIII0.ang 4 + (row5XIII0.ang 5 + (row5XIII0.ang 6 + (row5XIII0.ang 7 + (0)))))))) = ((11 / 3 : ℚ) : ℝ) * π
  push_cast
  linarith [row5XIII0_f1, row5XIII0_f2, row5XIII0_f4, row5XIII0_f5, row5XIII0_f6, row5XIII0_f7]

theorem row5XIII0_rowsum : (row5XIII0.rowSum = row5XIII0.printedSum.eval row5XIII0.adefs row5XIII0.ang ↔ row5XIII0.sym ∉ ["5-I", "5-VIII-0"]) := by
  refine iff_of_true ?_ (by decide)
  show row5XIII0.ang 0 + ((((1 : ℚ) : ℝ) * π - row5XIII0.ang 0) + (((1 / 2 : ℚ) : ℝ) * π + (row5XIII0.ang 3 + (((1 / 2 : ℚ) : ℝ) * π + ((((1 : ℚ) : ℝ) * π - row5XIII0.ang 3) + (((1 / 3 : ℚ) : ℝ) * π + (((1 / 3 : ℚ) : ℝ) * π + (0 + (0))))))))) = ((11 / 3 : ℚ) : ℝ) * π
  push_cast
  linarith [row5XIII0_f1, row5XIII0_f2, row5XIII0_f4, row5XIII0_f5, row5XIII0_f6, row5XIII0_f7]

theorem row5XIII0_link : convexHull ℝ row5XIII0.cornerSet = row5XIII0.piece := by
  have h0 : framePt true ![0, 0, 0] = !₂[0, 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h1 : framePt true ![1, 0, (1 / 2)] = !₂[1, 0, (1 / 2)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h2 : framePt true ![0, 1, 1] = !₂[1 / 2, √3 / 2, 2 * (1 / 2)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h3 : framePt true ![0, 0, (5 / 4)] = !₂[0, 0, (3 * (1 / 2) + (1)) / 2] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h4 : framePt true ![1, 0, (3 / 2)] = !₂[1, 0, (1 / 2) + (1)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h5 : framePt true ![0, 1, 1] = !₂[1 / 2, √3 / 2, 2 * (1 / 2)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  show convexHull ℝ {z | ∃ v ∈ [![0, 0, 0], ![1, 0, (1 / 2)], ![0, 1, 1], ![0, 0, (5 / 4)], ![1, 0, (3 / 2)], ![0, 1, 1]], z = framePt true v} = goldberg5XIII0 (1 / 2) 1
  unfold goldberg5XIII0
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, h0, h1, h2, h3, h4, h5]
  all_goals tauto

theorem row5XIII0_edges : ∀ e < row5XIII0.angs.length, row5XIII0.isEdge e = true → IsEdgeOf (convexHull ℝ row5XIII0.cornerSet)
    (row5XIII0.pt (row5XIII0.edge e).1) (row5XIII0.pt (row5XIII0.edge e).2.1) (row5XIII0.pt (row5XIII0.edge e).2.2.1) (row5XIII0.pt (row5XIII0.edge e).2.2.2) := by
  intro e hlt he
  have hl : row5XIII0.angs.length = 9 := rfl
  rw [hl] at hlt
  interval_cases e
  · exact row5XIII0.isEdgeOf_of 0 (by decide +kernel)
  · exact row5XIII0.isEdgeOf_of 1 (by decide +kernel)
  · exact row5XIII0.isEdgeOf_of 2 (by decide +kernel)
  · exact row5XIII0.isEdgeOf_of 3 (by decide +kernel)
  · exact row5XIII0.isEdgeOf_of 4 (by decide +kernel)
  · exact row5XIII0.isEdgeOf_of 5 (by decide +kernel)
  · exact row5XIII0.isEdgeOf_of 6 (by decide +kernel)
  · exact row5XIII0.isEdgeOf_of 7 (by decide +kernel)
  · exact absurd he (by decide)

/-! ### 5-XIV-1 -/


theorem row5XIV1_l0 : row5XIV1.len 0 = ((1 / 2 : ℚ) : ℝ) * √((5 : ℚ) : ℝ) := row5XIV1.len_nf 0 (1 / 2) 5 (by decide +kernel)

theorem row5XIV1_l1 : row5XIV1.len 1 = ((1 : ℚ) : ℝ) * √((2 : ℚ) : ℝ) := row5XIV1.len_nf 1 1 2 (by decide +kernel)

theorem row5XIV1_l2 : row5XIV1.len 2 = ((1 / 2 : ℚ) : ℝ) * √((13 : ℚ) : ℝ) := row5XIV1.len_nf 2 (1 / 2) 13 (by decide +kernel)

theorem row5XIV1_l3 : row5XIV1.len 3 = ((1 : ℚ) : ℝ) * √((2 : ℚ) : ℝ) := row5XIV1.len_nf 3 1 2 (by decide +kernel)

theorem row5XIV1_l4 : row5XIV1.len 4 = ((1 / 2 : ℚ) : ℝ) * √((13 : ℚ) : ℝ) := row5XIV1.len_nf 4 (1 / 2) 13 (by decide +kernel)

theorem row5XIV1_l5 : row5XIV1.len 5 = ((1 / 2 : ℚ) : ℝ) * √((5 : ℚ) : ℝ) := row5XIV1.len_nf 5 (1 / 2) 5 (by decide +kernel)

theorem row5XIV1_l6 : row5XIV1.len 6 = ((7 / 3 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5XIV1.len_nf 6 (7 / 3) 1 (by decide +kernel)

theorem row5XIV1_l7 : row5XIV1.len 7 = ((17 / 6 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5XIV1.len_nf 7 (17 / 6) 1 (by decide +kernel)

theorem row5XIV1_l8 : row5XIV1.len 8 = ((1 / 3 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5XIV1.len_nf 8 (1 / 3) 1 (by decide +kernel)

theorem row5XIV1_a0 : row5XIV1.ang 0 = arccos (((7 / 3 : ℚ) : ℝ) / √((392 / 45 : ℚ) : ℝ)) :=
  row5XIV1.ang_nf 0 (7 / 3) (392 / 45) (by decide +kernel)

theorem row5XIV1_a1 : row5XIV1.ang 1 = arccos (((-17 / 12 : ℚ) : ℝ) / √((1445 / 288 : ℚ) : ℝ)) :=
  row5XIV1.ang_nf 1 (-17 / 12) (1445 / 288) (by decide +kernel)

theorem row5XIV1_a2 : row5XIV1.ang 2 = arccos (((-7 / 39 : ℚ) : ℝ) / √((1960 / 1521 : ℚ) : ℝ)) :=
  row5XIV1.ang_nf 2 (-7 / 39) (1960 / 1521) (by decide +kernel)

theorem row5XIV1_a3 : row5XIV1.ang 3 = arccos (((7 / 6 : ℚ) : ℝ) / √((245 / 72 : ℚ) : ℝ)) :=
  row5XIV1.ang_nf 3 (7 / 6) (245 / 72) (by decide +kernel)

theorem row5XIV1_a4 : row5XIV1.ang 4 = arccos (((17 / 78 : ℚ) : ℝ) / √((2890 / 1521 : ℚ) : ℝ)) :=
  row5XIV1.ang_nf 4 (17 / 78) (2890 / 1521) (by decide +kernel)

theorem row5XIV1_a5 : row5XIV1.ang 5 = arccos (((-7 / 3 : ℚ) : ℝ) / √((392 / 45 : ℚ) : ℝ)) :=
  row5XIV1.ang_nf 5 (-7 / 3) (392 / 45) (by decide +kernel)

theorem row5XIV1_a6 : row5XIV1.ang 6 = arccos (((1 / 2 : ℚ) : ℝ) / √((1 : ℚ) : ℝ)) :=
  row5XIV1.ang_nf 6 (1 / 2) 1 (by decide +kernel)

theorem row5XIV1_a7 : row5XIV1.ang 7 = arccos (((1 / 2 : ℚ) : ℝ) / √((1 : ℚ) : ℝ)) :=
  row5XIV1.ang_nf 7 (1 / 2) 1 (by decide +kernel)

theorem row5XIV1_a8 : row5XIV1.ang 8 = arccos (((1 / 2 : ℚ) : ℝ) / √((1 : ℚ) : ℝ)) :=
  row5XIV1.ang_nf 8 (1 / 2) 1 (by decide +kernel)

theorem row5XIV1_f3 : row5XIV1.ang 3 = π - row5XIV1.ang 1 := by
  rw [row5XIV1_a3, row5XIV1_a1] <;> exact arccos_supp_of (by decide +kernel)

theorem row5XIV1_f4 : row5XIV1.ang 4 = π - row5XIV1.ang 2 := by
  rw [row5XIV1_a4, row5XIV1_a2] <;> exact arccos_supp_of (by decide +kernel)

theorem row5XIV1_f5 : row5XIV1.ang 5 = π - row5XIV1.ang 0 := by
  rw [row5XIV1_a5, row5XIV1_a0] <;> exact arccos_supp_of (by decide +kernel)

theorem row5XIV1_f6 : row5XIV1.ang 6 = π / 3 := by
  rw [row5XIV1_a6] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5XIV1_f7 : row5XIV1.ang 7 = π / 3 := by
  rw [row5XIV1_a7] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5XIV1_f8 : row5XIV1.ang 8 = π / 3 := by
  rw [row5XIV1_a8] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5XIV1_cL0 : row5XIV1.holds (true, 0) := by
  show row5XIV1.len 0 = row5XIV1.len 0
  rw [row5XIV1_l0] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIV1_cL1 : row5XIV1.holds (true, 1) := by
  show row5XIV1.len 1 = row5XIV1.len 1
  rw [row5XIV1_l1] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIV1_cL2 : row5XIV1.holds (true, 2) := by
  show row5XIV1.len 2 = row5XIV1.len 2
  rw [row5XIV1_l2] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIV1_cL3 : row5XIV1.holds (true, 3) := by
  show row5XIV1.len 3 = row5XIV1.len 1
  rw [row5XIV1_l1, row5XIV1_l3] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIV1_cL4 : row5XIV1.holds (true, 4) := by
  show row5XIV1.len 4 = row5XIV1.len 2
  rw [row5XIV1_l2, row5XIV1_l4] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIV1_cL5 : row5XIV1.holds (true, 5) := by
  show row5XIV1.len 5 = row5XIV1.len 0
  rw [row5XIV1_l0, row5XIV1_l5] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIV1_cL6 : row5XIV1.holds (true, 6) := by
  show row5XIV1.len 6 = row5XIV1.len 6
  rw [row5XIV1_l6] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIV1_cL7 : row5XIV1.holds (true, 7) := by
  show row5XIV1.len 7 = row5XIV1.len 7
  rw [row5XIV1_l7] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIV1_cL8 : row5XIV1.holds (true, 8) := by
  show row5XIV1.len 8 = row5XIV1.len 8
  rw [row5XIV1_l8] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIV1_cA0 : row5XIV1.holds (false, 0) := by
  show row5XIV1.ang 0 = row5XIV1.ang 0
  (try push_cast)
  linarith [row5XIV1_f3, row5XIV1_f4, row5XIV1_f5, row5XIV1_f6, row5XIV1_f7, row5XIV1_f8]

theorem row5XIV1_cA1 : row5XIV1.holds (false, 1) := by
  show row5XIV1.ang 1 = row5XIV1.ang 1
  (try push_cast)
  linarith [row5XIV1_f3, row5XIV1_f4, row5XIV1_f5, row5XIV1_f6, row5XIV1_f7, row5XIV1_f8]

theorem row5XIV1_cA2 : row5XIV1.holds (false, 2) := by
  show row5XIV1.ang 2 = row5XIV1.ang 2
  (try push_cast)
  linarith [row5XIV1_f3, row5XIV1_f4, row5XIV1_f5, row5XIV1_f6, row5XIV1_f7, row5XIV1_f8]

theorem row5XIV1_cA3 : row5XIV1.holds (false, 3) := by
  show row5XIV1.ang 3 = (((1 : ℚ) : ℝ) * π - row5XIV1.ang 1)
  (try push_cast)
  linarith [row5XIV1_f3, row5XIV1_f4, row5XIV1_f5, row5XIV1_f6, row5XIV1_f7, row5XIV1_f8]

theorem row5XIV1_cA4 : row5XIV1.holds (false, 4) := by
  show row5XIV1.ang 4 = (((1 : ℚ) : ℝ) * π - row5XIV1.ang 2)
  (try push_cast)
  linarith [row5XIV1_f3, row5XIV1_f4, row5XIV1_f5, row5XIV1_f6, row5XIV1_f7, row5XIV1_f8]

theorem row5XIV1_cA5 : row5XIV1.holds (false, 5) := by
  show row5XIV1.ang 5 = (((1 : ℚ) : ℝ) * π - row5XIV1.ang 0)
  (try push_cast)
  linarith [row5XIV1_f3, row5XIV1_f4, row5XIV1_f5, row5XIV1_f6, row5XIV1_f7, row5XIV1_f8]

theorem row5XIV1_cA6 : row5XIV1.holds (false, 6) := by
  show row5XIV1.ang 6 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5XIV1_f3, row5XIV1_f4, row5XIV1_f5, row5XIV1_f6, row5XIV1_f7, row5XIV1_f8]

theorem row5XIV1_cA7 : row5XIV1.holds (false, 7) := by
  show row5XIV1.ang 7 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5XIV1_f3, row5XIV1_f4, row5XIV1_f5, row5XIV1_f6, row5XIV1_f7, row5XIV1_f8]

theorem row5XIV1_cA8 : row5XIV1.holds (false, 8) := by
  show row5XIV1.ang 8 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5XIV1_f3, row5XIV1_f4, row5XIV1_f5, row5XIV1_f6, row5XIV1_f7, row5XIV1_f8]

theorem row5XIV1_cells : ∀ c ∈ row5XIV1.cells, (row5XIV1.holds c ↔ (row5XIV1.sym, c) ∉ goldbergDisagreements) := by
  intro c hc
  rw [show row5XIV1.cells = [(true, 0), (true, 1), (true, 2), (true, 3), (true, 4), (true, 5), (true, 6), (true, 7), (true, 8), (false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 5), (false, 6), (false, 7), (false, 8)] by decide] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true row5XIV1_cL0 (by decide)
  · exact iff_of_true row5XIV1_cL1 (by decide)
  · exact iff_of_true row5XIV1_cL2 (by decide)
  · exact iff_of_true row5XIV1_cL3 (by decide)
  · exact iff_of_true row5XIV1_cL4 (by decide)
  · exact iff_of_true row5XIV1_cL5 (by decide)
  · exact iff_of_true row5XIV1_cL6 (by decide)
  · exact iff_of_true row5XIV1_cL7 (by decide)
  · exact iff_of_true row5XIV1_cL8 (by decide)
  · exact iff_of_true row5XIV1_cA0 (by decide)
  · exact iff_of_true row5XIV1_cA1 (by decide)
  · exact iff_of_true row5XIV1_cA2 (by decide)
  · exact iff_of_true row5XIV1_cA3 (by decide)
  · exact iff_of_true row5XIV1_cA4 (by decide)
  · exact iff_of_true row5XIV1_cA5 (by decide)
  · exact iff_of_true row5XIV1_cA6 (by decide)
  · exact iff_of_true row5XIV1_cA7 (by decide)
  · exact iff_of_true row5XIV1_cA8 (by decide)

theorem row5XIV1_sum : row5XIV1.angleSum = row5XIV1.trueSum.eval row5XIV1.adefs row5XIV1.ang := by
  show row5XIV1.ang 0 + (row5XIV1.ang 1 + (row5XIV1.ang 2 + (row5XIV1.ang 3 + (row5XIV1.ang 4 + (row5XIV1.ang 5 + (row5XIV1.ang 6 + (row5XIV1.ang 7 + (row5XIV1.ang 8 + (0))))))))) = ((4 : ℚ) : ℝ) * π
  push_cast
  linarith [row5XIV1_f3, row5XIV1_f4, row5XIV1_f5, row5XIV1_f6, row5XIV1_f7, row5XIV1_f8]

theorem row5XIV1_psum : (row5XIV1.angleSum = row5XIV1.printedSum.eval row5XIV1.adefs row5XIV1.ang ↔ row5XIV1.sym ≠ "5-VIII-0") := by
  refine iff_of_true ?_ (by decide)
  show row5XIV1.ang 0 + (row5XIV1.ang 1 + (row5XIV1.ang 2 + (row5XIV1.ang 3 + (row5XIV1.ang 4 + (row5XIV1.ang 5 + (row5XIV1.ang 6 + (row5XIV1.ang 7 + (row5XIV1.ang 8 + (0))))))))) = ((4 : ℚ) : ℝ) * π
  push_cast
  linarith [row5XIV1_f3, row5XIV1_f4, row5XIV1_f5, row5XIV1_f6, row5XIV1_f7, row5XIV1_f8]

theorem row5XIV1_rowsum : (row5XIV1.rowSum = row5XIV1.printedSum.eval row5XIV1.adefs row5XIV1.ang ↔ row5XIV1.sym ∉ ["5-I", "5-VIII-0"]) := by
  refine iff_of_true ?_ (by decide)
  show row5XIV1.ang 0 + (row5XIV1.ang 1 + (row5XIV1.ang 2 + ((((1 : ℚ) : ℝ) * π - row5XIV1.ang 1) + ((((1 : ℚ) : ℝ) * π - row5XIV1.ang 2) + ((((1 : ℚ) : ℝ) * π - row5XIV1.ang 0) + (((1 / 3 : ℚ) : ℝ) * π + (((1 / 3 : ℚ) : ℝ) * π + (((1 / 3 : ℚ) : ℝ) * π + (0))))))))) = ((4 : ℚ) : ℝ) * π
  push_cast
  linarith [row5XIV1_f3, row5XIV1_f4, row5XIV1_f5, row5XIV1_f6, row5XIV1_f7, row5XIV1_f8]

theorem row5XIV1_link : convexHull ℝ row5XIV1.cornerSet = row5XIV1.piece := by
  have h0 : framePt true ![0, 0, 0] = !₂[0, 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h1 : framePt true ![1, 0, (1 / 2)] = !₂[1, 0, (1 / 2)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h2 : framePt true ![0, 1, (3 / 2)] = !₂[1 / 2, √3 / 2, (1 / 2) + (1)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h3 : framePt true ![0, 0, (7 / 3)] = !₂[0, 0, 2 * (1 / 2) + (1) + (1 / 3)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h4 : framePt true ![1, 0, (10 / 3)] = !₂[1, 0, 2 * (1 / 2) + 2 * (1) + (1 / 3)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h5 : framePt true ![0, 1, (11 / 6)] = !₂[1 / 2, √3 / 2, (1 / 2) + (1) + (1 / 3)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  show convexHull ℝ {z | ∃ v ∈ [![0, 0, 0], ![1, 0, (1 / 2)], ![0, 1, (3 / 2)], ![0, 0, (7 / 3)], ![1, 0, (10 / 3)], ![0, 1, (11 / 6)]], z = framePt true v} = goldberg5XIV1 (1 / 2) 1 (1 / 3)
  unfold goldberg5XIV1
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, h0, h1, h2, h3, h4, h5]
  all_goals tauto

theorem row5XIV1_edges : ∀ e < row5XIV1.angs.length, row5XIV1.isEdge e = true → IsEdgeOf (convexHull ℝ row5XIV1.cornerSet)
    (row5XIV1.pt (row5XIV1.edge e).1) (row5XIV1.pt (row5XIV1.edge e).2.1) (row5XIV1.pt (row5XIV1.edge e).2.2.1) (row5XIV1.pt (row5XIV1.edge e).2.2.2) := by
  intro e hlt he
  have hl : row5XIV1.angs.length = 9 := rfl
  rw [hl] at hlt
  interval_cases e
  · exact row5XIV1.isEdgeOf_of 0 (by decide +kernel)
  · exact row5XIV1.isEdgeOf_of 1 (by decide +kernel)
  · exact row5XIV1.isEdgeOf_of 2 (by decide +kernel)
  · exact row5XIV1.isEdgeOf_of 3 (by decide +kernel)
  · exact row5XIV1.isEdgeOf_of 4 (by decide +kernel)
  · exact row5XIV1.isEdgeOf_of 5 (by decide +kernel)
  · exact row5XIV1.isEdgeOf_of 6 (by decide +kernel)
  · exact row5XIV1.isEdgeOf_of 7 (by decide +kernel)
  · exact row5XIV1.isEdgeOf_of 8 (by decide +kernel)

/-! ### 5-XIV-0 -/


theorem row5XIV0_l0 : row5XIV0.len 0 = ((1 / 2 : ℚ) : ℝ) * √((5 : ℚ) : ℝ) := row5XIV0.len_nf 0 (1 / 2) 5 (by decide +kernel)

theorem row5XIV0_l1 : row5XIV0.len 1 = ((1 : ℚ) : ℝ) * √((2 : ℚ) : ℝ) := row5XIV0.len_nf 1 1 2 (by decide +kernel)

theorem row5XIV0_l2 : row5XIV0.len 2 = ((1 / 2 : ℚ) : ℝ) * √((13 : ℚ) : ℝ) := row5XIV0.len_nf 2 (1 / 2) 13 (by decide +kernel)

theorem row5XIV0_l3 : row5XIV0.len 3 = ((1 : ℚ) : ℝ) * √((2 : ℚ) : ℝ) := row5XIV0.len_nf 3 1 2 (by decide +kernel)

theorem row5XIV0_l4 : row5XIV0.len 4 = ((1 / 2 : ℚ) : ℝ) * √((13 : ℚ) : ℝ) := row5XIV0.len_nf 4 (1 / 2) 13 (by decide +kernel)

theorem row5XIV0_l5 : row5XIV0.len 5 = ((1 / 2 : ℚ) : ℝ) * √((5 : ℚ) : ℝ) := row5XIV0.len_nf 5 (1 / 2) 5 (by decide +kernel)

theorem row5XIV0_l6 : row5XIV0.len 6 = ((2 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5XIV0.len_nf 6 2 1 (by decide +kernel)

theorem row5XIV0_l7 : row5XIV0.len 7 = ((5 / 2 : ℚ) : ℝ) * √((1 : ℚ) : ℝ) := row5XIV0.len_nf 7 (5 / 2) 1 (by decide +kernel)

theorem row5XIV0_a0 : row5XIV0.ang 0 = arccos (((2 : ℚ) : ℝ) / √((32 / 5 : ℚ) : ℝ)) :=
  row5XIV0.ang_nf 0 2 (32 / 5) (by decide +kernel)

theorem row5XIV0_a1 : row5XIV0.ang 1 = arccos (((-5 / 4 : ℚ) : ℝ) / √((125 / 32 : ℚ) : ℝ)) :=
  row5XIV0.ang_nf 1 (-5 / 4) (125 / 32) (by decide +kernel)

theorem row5XIV0_a2 : row5XIV0.ang 2 = arccos (((-2 / 13 : ℚ) : ℝ) / √((160 / 169 : ℚ) : ℝ)) :=
  row5XIV0.ang_nf 2 (-2 / 13) (160 / 169) (by decide +kernel)

theorem row5XIV0_a3 : row5XIV0.ang 3 = arccos (((1 : ℚ) : ℝ) / √((5 / 2 : ℚ) : ℝ)) :=
  row5XIV0.ang_nf 3 1 (5 / 2) (by decide +kernel)

theorem row5XIV0_a4 : row5XIV0.ang 4 = arccos (((5 / 26 : ℚ) : ℝ) / √((250 / 169 : ℚ) : ℝ)) :=
  row5XIV0.ang_nf 4 (5 / 26) (250 / 169) (by decide +kernel)

theorem row5XIV0_a5 : row5XIV0.ang 5 = arccos (((-2 : ℚ) : ℝ) / √((32 / 5 : ℚ) : ℝ)) :=
  row5XIV0.ang_nf 5 (-2) (32 / 5) (by decide +kernel)

theorem row5XIV0_a6 : row5XIV0.ang 6 = arccos (((1 / 2 : ℚ) : ℝ) / √((1 : ℚ) : ℝ)) :=
  row5XIV0.ang_nf 6 (1 / 2) 1 (by decide +kernel)

theorem row5XIV0_a7 : row5XIV0.ang 7 = arccos (((1 / 2 : ℚ) : ℝ) / √((1 : ℚ) : ℝ)) :=
  row5XIV0.ang_nf 7 (1 / 2) 1 (by decide +kernel)

theorem row5XIV0_f3 : row5XIV0.ang 3 = π - row5XIV0.ang 1 := by
  rw [row5XIV0_a3, row5XIV0_a1] <;> exact arccos_supp_of (by decide +kernel)

theorem row5XIV0_f4 : row5XIV0.ang 4 = π - row5XIV0.ang 2 := by
  rw [row5XIV0_a4, row5XIV0_a2] <;> exact arccos_supp_of (by decide +kernel)

theorem row5XIV0_f5 : row5XIV0.ang 5 = π - row5XIV0.ang 0 := by
  rw [row5XIV0_a5, row5XIV0_a0] <;> exact arccos_supp_of (by decide +kernel)

theorem row5XIV0_f6 : row5XIV0.ang 6 = π / 3 := by
  rw [row5XIV0_a6] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5XIV0_f7 : row5XIV0.ang 7 = π / 3 := by
  rw [row5XIV0_a7] <;> exact arccos_pi_div_three_of (by decide +kernel)

theorem row5XIV0_cL0 : row5XIV0.holds (true, 0) := by
  show row5XIV0.len 0 = row5XIV0.len 0
  rw [row5XIV0_l0] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIV0_cL1 : row5XIV0.holds (true, 1) := by
  show row5XIV0.len 1 = row5XIV0.len 1
  rw [row5XIV0_l1] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIV0_cL2 : row5XIV0.holds (true, 2) := by
  show row5XIV0.len 2 = row5XIV0.len 2
  rw [row5XIV0_l2] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIV0_cL3 : row5XIV0.holds (true, 3) := by
  show row5XIV0.len 3 = row5XIV0.len 1
  rw [row5XIV0_l1, row5XIV0_l3] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIV0_cL4 : row5XIV0.holds (true, 4) := by
  show row5XIV0.len 4 = row5XIV0.len 2
  rw [row5XIV0_l2, row5XIV0_l4] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIV0_cL5 : row5XIV0.holds (true, 5) := by
  show row5XIV0.len 5 = row5XIV0.len 0
  rw [row5XIV0_l0, row5XIV0_l5] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIV0_cL6 : row5XIV0.holds (true, 6) := by
  show row5XIV0.len 6 = row5XIV0.len 6
  rw [row5XIV0_l6] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIV0_cL7 : row5XIV0.holds (true, 7) := by
  show row5XIV0.len 7 = row5XIV0.len 7
  rw [row5XIV0_l7] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

theorem row5XIV0_cL8 : row5XIV0.holds (true, 8) := by
  show row5XIV0.len 8 = ((0 : ℚ) : ℝ)
  rw [row5XIV0.len_eq, show row5XIV0.lenQ 8 = 0 by decide +kernel]; push_cast; simp

theorem row5XIV0_cA0 : row5XIV0.holds (false, 0) := by
  show row5XIV0.ang 0 = row5XIV0.ang 0
  (try push_cast)
  linarith [row5XIV0_f3, row5XIV0_f4, row5XIV0_f5, row5XIV0_f6, row5XIV0_f7]

theorem row5XIV0_cA1 : row5XIV0.holds (false, 1) := by
  show row5XIV0.ang 1 = row5XIV0.ang 1
  (try push_cast)
  linarith [row5XIV0_f3, row5XIV0_f4, row5XIV0_f5, row5XIV0_f6, row5XIV0_f7]

theorem row5XIV0_cA2 : row5XIV0.holds (false, 2) := by
  show row5XIV0.ang 2 = row5XIV0.ang 2
  (try push_cast)
  linarith [row5XIV0_f3, row5XIV0_f4, row5XIV0_f5, row5XIV0_f6, row5XIV0_f7]

theorem row5XIV0_cA3 : row5XIV0.holds (false, 3) := by
  show row5XIV0.ang 3 = (((1 : ℚ) : ℝ) * π - row5XIV0.ang 1)
  (try push_cast)
  linarith [row5XIV0_f3, row5XIV0_f4, row5XIV0_f5, row5XIV0_f6, row5XIV0_f7]

theorem row5XIV0_cA4 : row5XIV0.holds (false, 4) := by
  show row5XIV0.ang 4 = (((1 : ℚ) : ℝ) * π - row5XIV0.ang 2)
  (try push_cast)
  linarith [row5XIV0_f3, row5XIV0_f4, row5XIV0_f5, row5XIV0_f6, row5XIV0_f7]

theorem row5XIV0_cA5 : row5XIV0.holds (false, 5) := by
  show row5XIV0.ang 5 = (((1 : ℚ) : ℝ) * π - row5XIV0.ang 0)
  (try push_cast)
  linarith [row5XIV0_f3, row5XIV0_f4, row5XIV0_f5, row5XIV0_f6, row5XIV0_f7]

theorem row5XIV0_cA6 : row5XIV0.holds (false, 6) := by
  show row5XIV0.ang 6 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5XIV0_f3, row5XIV0_f4, row5XIV0_f5, row5XIV0_f6, row5XIV0_f7]

theorem row5XIV0_cA7 : row5XIV0.holds (false, 7) := by
  show row5XIV0.ang 7 = ((1 / 3 : ℚ) : ℝ) * π
  (try push_cast)
  linarith [row5XIV0_f3, row5XIV0_f4, row5XIV0_f5, row5XIV0_f6, row5XIV0_f7]

theorem row5XIV0_cA8 : row5XIV0.holds (false, 8) := rfl

theorem row5XIV0_cells : ∀ c ∈ row5XIV0.cells, (row5XIV0.holds c ↔ (row5XIV0.sym, c) ∉ goldbergDisagreements) := by
  intro c hc
  rw [show row5XIV0.cells = [(true, 0), (true, 1), (true, 2), (true, 3), (true, 4), (true, 5), (true, 6), (true, 7), (true, 8), (false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 5), (false, 6), (false, 7), (false, 8)] by decide] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true row5XIV0_cL0 (by decide)
  · exact iff_of_true row5XIV0_cL1 (by decide)
  · exact iff_of_true row5XIV0_cL2 (by decide)
  · exact iff_of_true row5XIV0_cL3 (by decide)
  · exact iff_of_true row5XIV0_cL4 (by decide)
  · exact iff_of_true row5XIV0_cL5 (by decide)
  · exact iff_of_true row5XIV0_cL6 (by decide)
  · exact iff_of_true row5XIV0_cL7 (by decide)
  · exact iff_of_true row5XIV0_cL8 (by decide)
  · exact iff_of_true row5XIV0_cA0 (by decide)
  · exact iff_of_true row5XIV0_cA1 (by decide)
  · exact iff_of_true row5XIV0_cA2 (by decide)
  · exact iff_of_true row5XIV0_cA3 (by decide)
  · exact iff_of_true row5XIV0_cA4 (by decide)
  · exact iff_of_true row5XIV0_cA5 (by decide)
  · exact iff_of_true row5XIV0_cA6 (by decide)
  · exact iff_of_true row5XIV0_cA7 (by decide)
  · exact iff_of_true row5XIV0_cA8 (by decide)

theorem row5XIV0_sum : row5XIV0.angleSum = row5XIV0.trueSum.eval row5XIV0.adefs row5XIV0.ang := by
  show row5XIV0.ang 0 + (row5XIV0.ang 1 + (row5XIV0.ang 2 + (row5XIV0.ang 3 + (row5XIV0.ang 4 + (row5XIV0.ang 5 + (row5XIV0.ang 6 + (row5XIV0.ang 7 + (0)))))))) = ((11 / 3 : ℚ) : ℝ) * π
  push_cast
  linarith [row5XIV0_f3, row5XIV0_f4, row5XIV0_f5, row5XIV0_f6, row5XIV0_f7]

theorem row5XIV0_psum : (row5XIV0.angleSum = row5XIV0.printedSum.eval row5XIV0.adefs row5XIV0.ang ↔ row5XIV0.sym ≠ "5-VIII-0") := by
  refine iff_of_true ?_ (by decide)
  show row5XIV0.ang 0 + (row5XIV0.ang 1 + (row5XIV0.ang 2 + (row5XIV0.ang 3 + (row5XIV0.ang 4 + (row5XIV0.ang 5 + (row5XIV0.ang 6 + (row5XIV0.ang 7 + (0)))))))) = ((11 / 3 : ℚ) : ℝ) * π
  push_cast
  linarith [row5XIV0_f3, row5XIV0_f4, row5XIV0_f5, row5XIV0_f6, row5XIV0_f7]

theorem row5XIV0_rowsum : (row5XIV0.rowSum = row5XIV0.printedSum.eval row5XIV0.adefs row5XIV0.ang ↔ row5XIV0.sym ∉ ["5-I", "5-VIII-0"]) := by
  refine iff_of_true ?_ (by decide)
  show row5XIV0.ang 0 + (row5XIV0.ang 1 + (row5XIV0.ang 2 + ((((1 : ℚ) : ℝ) * π - row5XIV0.ang 1) + ((((1 : ℚ) : ℝ) * π - row5XIV0.ang 2) + ((((1 : ℚ) : ℝ) * π - row5XIV0.ang 0) + (((1 / 3 : ℚ) : ℝ) * π + (((1 / 3 : ℚ) : ℝ) * π + (0 + (0))))))))) = ((11 / 3 : ℚ) : ℝ) * π
  push_cast
  linarith [row5XIV0_f3, row5XIV0_f4, row5XIV0_f5, row5XIV0_f6, row5XIV0_f7]

theorem row5XIV0_link : convexHull ℝ row5XIV0.cornerSet = row5XIV0.piece := by
  have h0 : framePt true ![0, 0, 0] = !₂[0, 0, 0] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h1 : framePt true ![1, 0, (1 / 2)] = !₂[1, 0, (1 / 2)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h2 : framePt true ![0, 1, (3 / 2)] = !₂[1 / 2, √3 / 2, (1 / 2) + (1)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h3 : framePt true ![0, 0, 2] = !₂[0, 0, 2 * (1 / 2) + (1)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h4 : framePt true ![1, 0, 3] = !₂[1, 0, 2 * (1 / 2) + 2 * (1)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have h5 : framePt true ![0, 1, (3 / 2)] = !₂[1 / 2, √3 / 2, (1 / 2) + (1)] := by
    ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  show convexHull ℝ {z | ∃ v ∈ [![0, 0, 0], ![1, 0, (1 / 2)], ![0, 1, (3 / 2)], ![0, 0, 2], ![1, 0, 3], ![0, 1, (3 / 2)]], z = framePt true v} = goldberg5XIV0 (1 / 2) 1
  unfold goldberg5XIV0
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, h0, h1, h2, h3, h4, h5]
  all_goals tauto

theorem row5XIV0_edges : ∀ e < row5XIV0.angs.length, row5XIV0.isEdge e = true → IsEdgeOf (convexHull ℝ row5XIV0.cornerSet)
    (row5XIV0.pt (row5XIV0.edge e).1) (row5XIV0.pt (row5XIV0.edge e).2.1) (row5XIV0.pt (row5XIV0.edge e).2.2.1) (row5XIV0.pt (row5XIV0.edge e).2.2.2) := by
  intro e hlt he
  have hl : row5XIV0.angs.length = 9 := rfl
  rw [hl] at hlt
  interval_cases e
  · exact row5XIV0.isEdgeOf_of 0 (by decide +kernel)
  · exact row5XIV0.isEdgeOf_of 1 (by decide +kernel)
  · exact row5XIV0.isEdgeOf_of 2 (by decide +kernel)
  · exact row5XIV0.isEdgeOf_of 3 (by decide +kernel)
  · exact row5XIV0.isEdgeOf_of 4 (by decide +kernel)
  · exact row5XIV0.isEdgeOf_of 5 (by decide +kernel)
  · exact row5XIV0.isEdgeOf_of 6 (by decide +kernel)
  · exact row5XIV0.isEdgeOf_of 7 (by decide +kernel)
  · exact absurd he (by decide)

end GoldbergRevisited
