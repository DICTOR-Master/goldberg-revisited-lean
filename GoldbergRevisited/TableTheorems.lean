module

public import GoldbergRevisited.TableRows

@[expose] public section

/-!
# Theorem 2: Goldberg's Table II against his construction

The nineteen rows at Goldberg's own construction (representatives of Table 4 of the paper):

* `table_pieces`: the corners of each row span the piece defined in `Statement` from Goldberg's construction;
* `table_edges`: every column with an angle is an edge of the piece, with the two facets named in the row;
* `table_cells`: every printed cell (lengths, angles, dashes: 334 cells) holds exactly when it is not one of
  the 25 cells of `goldbergDisagreements`;
* `table_counts`: 334 cells, 25 disagreements, each a printed cell;
* `table_sums`: the sum of the dihedral angles of each row, the printed sum right except for 5-VIII-0, and
  the printed cells adding up to the printed sum except for 5-I and 5-VIII-0;
* `g5VIII0_angleSum`: the angle sum of 5-VIII-0 is `45π/12`, not the printed `48π/12`;
* `g5I_lateral`: for every member of 5-I, the dihedral angles at the lateral edges add up to `π`;
* `g5VI0_radicals`: the three uncertain length cells of 5-VI-0, read with the radical restored, are the lengths
  of the construction, and as printed they are not.
-/

namespace GoldbergRevisited

open Set Real

theorem table_pieces :
    ∀ r ∈ goldbergTable, convexHull ℝ {z | ∃ v ∈ r.corners, z = framePt r.hex v} = r.piece := by
  intro r hr
  simp only [goldbergTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row5I_link
  · exact row5II1_link
  · exact row5II0_link
  · exact row5III_link
  · exact row5IV_link
  · exact row5V_link
  · exact row5VI1_link
  · exact row5VI0_link
  · exact row5VII_link
  · exact row5VIII1_link
  · exact row5VIII0_link
  · exact row5IX_link
  · exact row5X_link
  · exact row5XI_link
  · exact row5XII_link
  · exact row5XIII1_link
  · exact row5XIII0_link
  · exact row5XIV1_link
  · exact row5XIV0_link

theorem table_edges :
    ∀ r ∈ goldbergTable, ∀ e < r.angs.length, r.isEdge e = true →
      IsEdgeOf r.piece (r.pt (r.edge e).1) (r.pt (r.edge e).2.1) (r.pt (r.edge e).2.2.1) (r.pt (r.edge e).2.2.2) := by
  intro r hr
  simp only [goldbergTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← row5I_link]; exact row5I_edges
  · rw [← row5II1_link]; exact row5II1_edges
  · rw [← row5II0_link]; exact row5II0_edges
  · rw [← row5III_link]; exact row5III_edges
  · rw [← row5IV_link]; exact row5IV_edges
  · rw [← row5V_link]; exact row5V_edges
  · rw [← row5VI1_link]; exact row5VI1_edges
  · rw [← row5VI0_link]; exact row5VI0_edges
  · rw [← row5VII_link]; exact row5VII_edges
  · rw [← row5VIII1_link]; exact row5VIII1_edges
  · rw [← row5VIII0_link]; exact row5VIII0_edges
  · rw [← row5IX_link]; exact row5IX_edges
  · rw [← row5X_link]; exact row5X_edges
  · rw [← row5XI_link]; exact row5XI_edges
  · rw [← row5XII_link]; exact row5XII_edges
  · rw [← row5XIII1_link]; exact row5XIII1_edges
  · rw [← row5XIII0_link]; exact row5XIII0_edges
  · rw [← row5XIV1_link]; exact row5XIV1_edges
  · rw [← row5XIV0_link]; exact row5XIV0_edges

theorem table_cells :
    ∀ r ∈ goldbergTable, ∀ c ∈ r.cells, (r.holds c ↔ (r.sym, c) ∉ goldbergDisagreements) := by
  intro r hr
  simp only [goldbergTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row5I_cells
  · exact row5II1_cells
  · exact row5II0_cells
  · exact row5III_cells
  · exact row5IV_cells
  · exact row5V_cells
  · exact row5VI1_cells
  · exact row5VI0_cells
  · exact row5VII_cells
  · exact row5VIII1_cells
  · exact row5VIII0_cells
  · exact row5IX_cells
  · exact row5X_cells
  · exact row5XI_cells
  · exact row5XII_cells
  · exact row5XIII1_cells
  · exact row5XIII0_cells
  · exact row5XIV1_cells
  · exact row5XIV0_cells

theorem table_counts :
    (goldbergTable.map fun r => r.cells.length).sum = 334 ∧ goldbergDisagreements.length = 25 ∧
      (goldbergTable.map fun r => (r.cells.filter fun c => (r.sym, c) ∈ goldbergDisagreements).length).sum = 25 := by
  decide +kernel

theorem table_sums :
    ∀ r ∈ goldbergTable, r.angleSum = r.trueSum.eval r.adefs r.ang ∧
      (r.angleSum = r.printedSum.eval r.adefs r.ang ↔ r.sym ≠ "5-VIII-0") ∧
      (r.rowSum = r.printedSum.eval r.adefs r.ang ↔ r.sym ∉ ["5-I", "5-VIII-0"]) := by
  intro r hr
  simp only [goldbergTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨row5I_sum, row5I_psum, row5I_rowsum⟩
  · exact ⟨row5II1_sum, row5II1_psum, row5II1_rowsum⟩
  · exact ⟨row5II0_sum, row5II0_psum, row5II0_rowsum⟩
  · exact ⟨row5III_sum, row5III_psum, row5III_rowsum⟩
  · exact ⟨row5IV_sum, row5IV_psum, row5IV_rowsum⟩
  · exact ⟨row5V_sum, row5V_psum, row5V_rowsum⟩
  · exact ⟨row5VI1_sum, row5VI1_psum, row5VI1_rowsum⟩
  · exact ⟨row5VI0_sum, row5VI0_psum, row5VI0_rowsum⟩
  · exact ⟨row5VII_sum, row5VII_psum, row5VII_rowsum⟩
  · exact ⟨row5VIII1_sum, row5VIII1_psum, row5VIII1_rowsum⟩
  · exact ⟨row5VIII0_sum, row5VIII0_psum, row5VIII0_rowsum⟩
  · exact ⟨row5IX_sum, row5IX_psum, row5IX_rowsum⟩
  · exact ⟨row5X_sum, row5X_psum, row5X_rowsum⟩
  · exact ⟨row5XI_sum, row5XI_psum, row5XI_rowsum⟩
  · exact ⟨row5XII_sum, row5XII_psum, row5XII_rowsum⟩
  · exact ⟨row5XIII1_sum, row5XIII1_psum, row5XIII1_rowsum⟩
  · exact ⟨row5XIII0_sum, row5XIII0_psum, row5XIII0_rowsum⟩
  · exact ⟨row5XIV1_sum, row5XIV1_psum, row5XIV1_rowsum⟩
  · exact ⟨row5XIV0_sum, row5XIV0_psum, row5XIV0_rowsum⟩

theorem g5VIII0_angleSum : row5VIII0.angleSum = 45 * π / 12 ∧ row5VIII0.angleSum ≠ 48 * π / 12 := by
  have h := row5VIII0_sum
  have h2 : row5VIII0.trueSum.eval row5VIII0.adefs row5VIII0.ang = ((15 / 4 : ℚ) : ℝ) * π := rfl
  rw [h2] at h
  push_cast at h
  refine ⟨by rw [h]; ring, fun h' => ?_⟩
  have := Real.pi_pos
  linarith

theorem g5VI0_radicals :
    (row5VI0.len 0 = √3 / 2 ∧ row5VI0.len 2 = √3 / 2 ∧ row5VI0.len 4 = √2) ∧
      (row5VI0.len 0 ≠ 3 / 2 ∧ row5VI0.len 2 ≠ 3 / 2 ∧ row5VI0.len 4 ≠ 2) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3' : √3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
  have h2' : √2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  rw [row5VI0_l0, row5VI0_l2, row5VI0_l4]
  push_cast
  refine ⟨⟨by ring, by ring, by ring⟩, ?_, ?_, ?_⟩ <;> intro h <;> nlinarith

/-- **5-I, every member**: the dihedral angles at the three lateral edges add up to `π`, so the printed cell
`π - ξ - η` of the lateral edge `CF` holds for every triangular prism of the family -/
theorem g5I_lateral (b₁ c₁ c₂ d₁ d₂ d₃ : ℝ) (hb : b₁ ≠ 0) (hd : d₃ ≠ 0) :
    dihedral !₂[0, 0, 0] !₂[d₁, d₂, d₃] !₂[b₁, 0, 0] !₂[c₁, c₂, 0] +
      dihedral !₂[b₁, 0, 0] !₂[b₁ + d₁, d₂, d₃] !₂[0, 0, 0] !₂[c₁, c₂, 0] +
      dihedral !₂[c₁, c₂, 0] !₂[c₁ + d₁, c₂ + d₂, d₃] !₂[0, 0, 0] !₂[b₁, 0, 0] = π := by
  apply dihedral_prism
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · intro h
    have h2 := congrArg (fun z : Space => z 2) h
    have h0 := congrArg (fun z : Space => z 0) h
    simp only [perpTo, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h2 h0
    simp only [show (!₂[(0 : ℝ), 0, 0] : Space) = 0 from by ext i; fin_cases i <;> simp, sub_zero] at h2 h0
    simp at h2 h0
    rcases h2 with (h2 | h2) | h2
    · rw [h2, zero_div, zero_mul, sub_zero] at h0; exact hb h0
    · exact hd h2.2.2
    · exact hd h2

end GoldbergRevisited
