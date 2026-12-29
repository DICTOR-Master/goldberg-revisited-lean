module

public import GoldbergRevisited.Region

@[expose] public section

/-!
# Goldberg's counts n and p: the fifteen region certificates

For each entry where Goldberg names the region that his `n` (or, for the 1974 entries, `p`) copies fill, a region
certificate at the representative of Table 4: the copies are rational motions of the corners of the row (keeping
the Gram form of its frame), the region is a parallelepiped or a triangular prism, and `RCert.check` is decided in
the kernel. `regions_filled`: each region of `goldbergRegions` is made up exactly of that number of copies
with pairwise disjoint interiors.
-/

namespace GoldbergRevisited

open Set
open scoped Pointwise

/-- 5-I: 2 copies fill the parallelepiped -/
def rc5I : RCert where
  hex := false
  corners := row5I.corners
  mots := [⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
    ⟨![![(-1), 0, 0], ![0, (-1), 0], ![0, 0, (-1)]], ![6, 4, 3]⟩]
  par := true
  o := ![0, 0, 0]
  b := ![![1, 3, 0], ![1, 1, 3], ![4, 0, 0]]
  normals := [![3, 3, (-2)], ![3, 3, 2], ![0, 3, 2]]
  tets := [(0, 1, 2, 3), (1, 2, 3, 4), (2, 3, 4, 5)]

theorem rc5I_check : rc5I.check = true := by decide +kernel

theorem rc5I_region : FilledBy (goldberg5I 4 1 3 1 1 3) 2 (parReg !₂[0, 0, 0] !₂[1, 3, 0] !₂[1, 1, 3] !₂[4, 0, 0]) := by
  refine rc5I.filledBy rc5I_check row5I_link ?_
  rw [rc5I.region_true rc5I_check rfl]
  show parReg (framePt false ![0, 0, 0]) (framePt false ![1, 3, 0]) (framePt false ![1, 1, 3]) (framePt false ![4, 0, 0]) = _
  have e0 : framePt false ![0, 0, 0] = !₂[0, 0, 0] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e1 : framePt false ![1, 3, 0] = !₂[1, 3, 0] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e2 : framePt false ![1, 1, 3] = !₂[1, 1, 3] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e3 : framePt false ![4, 0, 0] = !₂[4, 0, 0] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  rw [e0, e1, e2, e3]

/-- 5-II-1: 4 copies fill the parallelepiped -/
def rc5II1 : RCert where
  hex := false
  corners := row5II1.corners
  mots := [⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
    ⟨![![1, 0, 0], ![0, (-1), 0], ![0, 0, (-1)]], ![0, 0, 3]⟩,
    ⟨![![(-1), 0, 0], ![0, (-1), 0], ![0, 0, 1]], ![0, 0, 3]⟩,
    ⟨![![(-1), 0, 0], ![0, 1, 0], ![0, 0, (-1)]], ![0, 0, 6]⟩]
  par := true
  o := ![(-2), 0, (-1 / 2)]
  b := ![![2, (-1), (1 / 2)], ![2, 1, (1 / 2)], ![0, 0, 6]]
  normals := [![0, (-1), 0], ![1, 0, 4], ![3, 8, 4], ![3, (-4), 4], ![3, (-8), (-4)], ![3, 4, (-4)], ![(-3), (-8), 4], ![(-3), 4, 4], ![(-3), 8, (-4)], ![(-3), (-4), (-4)]]
  tets := [(0, 1, 2, 3), (1, 2, 3, 4), (2, 3, 4, 5)]

theorem rc5II1_check : rc5II1.check = true := by decide +kernel

theorem rc5II1_region : FilledBy (goldberg5II1 2 1 (1 / 4) (3 / 2)) 4 (parReg !₂[-2, 0, -(1 / 2)] !₂[2, -1, 1 / 2] !₂[2, 1, 1 / 2] !₂[0, 0, 6]) := by
  refine rc5II1.filledBy rc5II1_check row5II1_link ?_
  rw [rc5II1.region_true rc5II1_check rfl]
  show parReg (framePt false ![(-2), 0, (-1 / 2)]) (framePt false ![2, (-1), (1 / 2)]) (framePt false ![2, 1, (1 / 2)]) (framePt false ![0, 0, 6]) = _
  have e0 : framePt false ![(-2), 0, (-1 / 2)] = !₂[-2, 0, -(1 / 2)] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e1 : framePt false ![2, (-1), (1 / 2)] = !₂[2, -1, 1 / 2] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e2 : framePt false ![2, 1, (1 / 2)] = !₂[2, 1, 1 / 2] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e3 : framePt false ![0, 0, 6] = !₂[0, 0, 6] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  rw [e0, e1, e2, e3]

/-- 5-II-0: 4 copies fill the parallelepiped -/
def rc5II0 : RCert where
  hex := false
  corners := row5II0.corners
  mots := [⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
    ⟨![![1, 0, 0], ![0, (-1), 0], ![0, 0, (-1)]], ![0, 0, 1]⟩,
    ⟨![![(-1), 0, 0], ![0, (-1), 0], ![0, 0, 1]], ![0, 0, 1]⟩,
    ⟨![![(-1), 0, 0], ![0, 1, 0], ![0, 0, (-1)]], ![0, 0, 2]⟩]
  par := true
  o := ![(-2), 0, (-1 / 2)]
  b := ![![2, (-1), (1 / 2)], ![2, 1, (1 / 2)], ![0, 0, 2]]
  normals := [![0, (-1), 0], ![1, 0, 4], ![1, 4, 4], ![1, (-4), (-4)], ![(-1), (-4), 4], ![(-1), 4, (-4)]]
  tets := [(0, 1, 2, 3), (1, 2, 3, 4)]

theorem rc5II0_check : rc5II0.check = true := by decide +kernel

theorem rc5II0_region : FilledBy (goldberg5II0 2 1 (1 / 4)) 4 (parReg !₂[-2, 0, -(1 / 2)] !₂[2, -1, 1 / 2] !₂[2, 1, 1 / 2] !₂[0, 0, 2]) := by
  refine rc5II0.filledBy rc5II0_check row5II0_link ?_
  rw [rc5II0.region_true rc5II0_check rfl]
  show parReg (framePt false ![(-2), 0, (-1 / 2)]) (framePt false ![2, (-1), (1 / 2)]) (framePt false ![2, 1, (1 / 2)]) (framePt false ![0, 0, 2]) = _
  have e0 : framePt false ![(-2), 0, (-1 / 2)] = !₂[-2, 0, -(1 / 2)] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e1 : framePt false ![2, (-1), (1 / 2)] = !₂[2, -1, 1 / 2] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e2 : framePt false ![2, 1, (1 / 2)] = !₂[2, 1, 1 / 2] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e3 : framePt false ![0, 0, 2] = !₂[0, 0, 2] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  rw [e0, e1, e2, e3]

/-- 5-III: 6 copies fill the parallelepiped -/
def rc5III : RCert where
  hex := false
  corners := row5III.corners
  mots := [⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
    ⟨![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], ![0, 0, 0]⟩,
    ⟨![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]], ![0, 0, 0]⟩,
    ⟨![![0, (-1), 0], ![(-1), 0, 0], ![0, 0, (-1)]], ![5, 5, 5]⟩,
    ⟨![![(-1), 0, 0], ![0, 0, (-1)], ![0, (-1), 0]], ![5, 5, 5]⟩,
    ⟨![![0, 0, (-1)], ![0, (-1), 0], ![(-1), 0, 0]], ![5, 5, 5]⟩]
  par := true
  o := ![0, 0, 0]
  b := ![![1, 3, 1], ![1, 1, 3], ![3, 1, 1]]
  normals := [![(-1), 0, 1], ![0, (-1), 1], ![(-2), 3, 3], ![3, (-2), 3], ![1, (-1), 0], ![3, 3, (-2)]]
  tets := [(0, 1, 2, 4), (0, 2, 3, 4)]

theorem rc5III_check : rc5III.check = true := by decide +kernel

theorem rc5III_region : FilledBy (goldberg5III 3 1) 6 (parReg !₂[0, 0, 0] !₂[1, 3, 1] !₂[1, 1, 3] !₂[3, 1, 1]) := by
  refine rc5III.filledBy rc5III_check row5III_link ?_
  rw [rc5III.region_true rc5III_check rfl]
  show parReg (framePt false ![0, 0, 0]) (framePt false ![1, 3, 1]) (framePt false ![1, 1, 3]) (framePt false ![3, 1, 1]) = _
  have e0 : framePt false ![0, 0, 0] = !₂[0, 0, 0] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e1 : framePt false ![1, 3, 1] = !₂[1, 3, 1] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e2 : framePt false ![1, 1, 3] = !₂[1, 1, 3] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e3 : framePt false ![3, 1, 1] = !₂[3, 1, 1] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  rw [e0, e1, e2, e3]

/-- 5-IV: 3 copies fill the parallelepiped -/
def rc5IV : RCert where
  hex := false
  corners := row5IV.corners
  mots := [⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
    ⟨![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], ![0, 0, 0]⟩,
    ⟨![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]], ![0, 0, 0]⟩]
  par := true
  o := ![0, 0, 0]
  b := ![![1, 3, 1], ![1, 1, 3], ![3, 1, 1]]
  normals := [![1, 0, (-1)], ![0, 1, (-1)], ![(-1), 1, 0]]
  tets := [(0, 1, 2, 4), (0, 2, 3, 4)]

theorem rc5IV_check : rc5IV.check = true := by decide +kernel

theorem rc5IV_region : FilledBy (goldberg5IV 3 1) 3 (parReg !₂[0, 0, 0] !₂[1, 3, 1] !₂[1, 1, 3] !₂[3, 1, 1]) := by
  refine rc5IV.filledBy rc5IV_check row5IV_link ?_
  rw [rc5IV.region_true rc5IV_check rfl]
  show parReg (framePt false ![0, 0, 0]) (framePt false ![1, 3, 1]) (framePt false ![1, 1, 3]) (framePt false ![3, 1, 1]) = _
  have e0 : framePt false ![0, 0, 0] = !₂[0, 0, 0] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e1 : framePt false ![1, 3, 1] = !₂[1, 3, 1] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e2 : framePt false ![1, 1, 3] = !₂[1, 1, 3] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e3 : framePt false ![3, 1, 1] = !₂[3, 1, 1] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  rw [e0, e1, e2, e3]

/-- 5-VIII-1: 8 copies fill the parallelepiped -/
def rc5VIII1 : RCert where
  hex := false
  corners := row5VIII1.corners
  mots := [⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
    ⟨![![(-1), 0, 0], ![0, 0, (-1)], ![0, (-1), 0]], ![(9 / 4), 1, 1]⟩,
    ⟨![![1, 0, 0], ![0, 0, 1], ![0, (-1), 0]], ![(7 / 4), 0, 1]⟩,
    ⟨![![(-1), 0, 0], ![0, (-1), 0], ![0, 0, 1]], ![4, 1, 0]⟩,
    ⟨![![(-1), 0, 0], ![0, 1, 0], ![0, 0, (-1)]], ![(15 / 2), 0, 1]⟩,
    ⟨![![1, 0, 0], ![0, 0, (-1)], ![0, 1, 0]], ![(21 / 4), 1, 0]⟩,
    ⟨![![(-1), 0, 0], ![0, 0, 1], ![0, 1, 0]], ![(23 / 4), 0, 0]⟩,
    ⟨![![1, 0, 0], ![0, (-1), 0], ![0, 0, (-1)]], ![(7 / 2), 1, 1]⟩]
  par := true
  o := ![0, 0, 0]
  b := ![![(1 / 2), 0, 1], ![7, 0, 0], ![0, 1, 0]]
  normals := [![0, 1, 1], ![2, (-1), 0], ![0, 1, (-1)], ![2, 0, 1], ![(-2), (-1), 0], ![4, 7, 5], ![4, (-2), 5], ![(-4), (-5), (-7)], ![(-4), (-5), 2], ![4, 5, (-7)], ![4, 5, 2], ![(-4), (-7), 5], ![(-4), 2, 5], ![(-4), 7, (-5)], ![(-4), (-2), (-5)], ![4, (-5), 7], ![4, (-5), (-2)], ![(-4), 5, 7], ![(-4), 5, (-2)], ![4, (-7), (-5)], ![4, 2, (-5)]]
  tets := [(0, 1, 2, 3), (1, 2, 3, 4), (2, 3, 4, 5)]

theorem rc5VIII1_check : rc5VIII1.check = true := by decide +kernel

theorem rc5VIII1_region : FilledBy (goldberg5VIII1 1 (1 / 2) 4) 8 (parReg !₂[0, 0, 0] !₂[1 / 2, 0, 1] !₂[7, 0, 0] !₂[0, 1, 0]) := by
  refine rc5VIII1.filledBy rc5VIII1_check row5VIII1_link ?_
  rw [rc5VIII1.region_true rc5VIII1_check rfl]
  show parReg (framePt false ![0, 0, 0]) (framePt false ![(1 / 2), 0, 1]) (framePt false ![7, 0, 0]) (framePt false ![0, 1, 0]) = _
  have e0 : framePt false ![0, 0, 0] = !₂[0, 0, 0] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e1 : framePt false ![(1 / 2), 0, 1] = !₂[1 / 2, 0, 1] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e2 : framePt false ![7, 0, 0] = !₂[7, 0, 0] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e3 : framePt false ![0, 1, 0] = !₂[0, 1, 0] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  rw [e0, e1, e2, e3]

/-- 5-VIII-0: 8 copies fill the parallelepiped -/
def rc5VIII0 : RCert where
  hex := false
  corners := row5VIII0.corners
  mots := [⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
    ⟨![![(-1), 0, 0], ![0, 0, (-1)], ![0, (-1), 0]], ![1, 1, 1]⟩,
    ⟨![![1, 0, 0], ![0, 0, 1], ![0, (-1), 0]], ![(1 / 2), 0, 1]⟩,
    ⟨![![(-1), 0, 0], ![0, (-1), 0], ![0, 0, 1]], ![(3 / 2), 1, 0]⟩,
    ⟨![![(-1), 0, 0], ![0, 1, 0], ![0, 0, (-1)]], ![(5 / 2), 0, 1]⟩,
    ⟨![![1, 0, 0], ![0, 0, (-1)], ![0, 1, 0]], ![(3 / 2), 1, 0]⟩,
    ⟨![![(-1), 0, 0], ![0, 0, 1], ![0, 1, 0]], ![2, 0, 0]⟩,
    ⟨![![1, 0, 0], ![0, (-1), 0], ![0, 0, (-1)]], ![1, 1, 1]⟩]
  par := true
  o := ![0, 0, 0]
  b := ![![(1 / 2), 0, 1], ![2, 0, 0], ![0, 1, 0]]
  normals := [![0, 1, 1], ![2, (-1), 0], ![0, 1, (-1)], ![2, 0, 1], ![(-2), (-1), 0], ![2, 0, (-1)]]
  tets := [(0, 1, 2, 3), (1, 2, 3, 4)]

theorem rc5VIII0_check : rc5VIII0.check = true := by decide +kernel

theorem rc5VIII0_region : FilledBy (goldberg5VIII0 1 (1 / 2)) 8 (parReg !₂[0, 0, 0] !₂[1 / 2, 0, 1] !₂[2, 0, 0] !₂[0, 1, 0]) := by
  refine rc5VIII0.filledBy rc5VIII0_check row5VIII0_link ?_
  rw [rc5VIII0.region_true rc5VIII0_check rfl]
  show parReg (framePt false ![0, 0, 0]) (framePt false ![(1 / 2), 0, 1]) (framePt false ![2, 0, 0]) (framePt false ![0, 1, 0]) = _
  have e0 : framePt false ![0, 0, 0] = !₂[0, 0, 0] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e1 : framePt false ![(1 / 2), 0, 1] = !₂[1 / 2, 0, 1] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e2 : framePt false ![2, 0, 0] = !₂[2, 0, 0] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e3 : framePt false ![0, 1, 0] = !₂[0, 1, 0] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  rw [e0, e1, e2, e3]

/-- 5-IX: 12 copies fill the parallelepiped -/
def rc5IX : RCert where
  hex := false
  corners := row5IX.corners
  mots := [⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
    ⟨![![(-1), 0, 0], ![0, (-1), 0], ![0, 0, 1]], ![0, 0, 0]⟩,
    ⟨![![1, 0, 0], ![0, (-1), 0], ![0, 0, (-1)]], ![0, 0, 0]⟩,
    ⟨![![(-1), 0, 0], ![0, 1, 0], ![0, 0, (-1)]], ![0, 0, 0]⟩,
    ⟨![![1, 0, 0], ![0, 0, 1], ![0, (-1), 0]], ![0, 0, 0]⟩,
    ⟨![![(-1), 0, 0], ![0, 0, 1], ![0, 1, 0]], ![0, 0, 0]⟩,
    ⟨![![1, 0, 0], ![0, 0, (-1)], ![0, 1, 0]], ![0, 0, 0]⟩,
    ⟨![![(-1), 0, 0], ![0, 0, (-1)], ![0, (-1), 0]], ![0, 0, 0]⟩,
    ⟨![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], ![0, 0, 0]⟩,
    ⟨![![0, 0, 1], ![(-1), 0, 0], ![0, (-1), 0]], ![0, 0, 0]⟩,
    ⟨![![0, 0, (-1)], ![1, 0, 0], ![0, (-1), 0]], ![0, 0, 0]⟩,
    ⟨![![0, 0, (-1)], ![(-1), 0, 0], ![0, 1, 0]], ![0, 0, 0]⟩]
  par := true
  o := ![(-1), (-1), (-1)]
  b := ![![0, 2, 0], ![0, 0, 2], ![2, 0, 0]]
  normals := [![1, 2, 0], ![0, 0, (-1)], ![0, (-1), 1], ![(-1), 0, 1], ![1, 0, 1], ![0, 1, 1], ![1, (-2), 0], ![1, 0, (-2)], ![(-1), 1, 0], ![1, 1, 0], ![1, 0, 2], ![0, 1, 2], ![0, 1, (-2)], ![1, (-4), 3], ![(-1), 4, 3], ![1, 4, (-3)], ![(-1), (-4), (-3)], ![1, 3, 4], ![(-1), 3, (-4)], ![1, (-3), (-4)], ![(-1), (-3), 4], ![3, 1, (-4)], ![3, (-1), 4], ![(-3), 1, 4], ![(-3), (-1), (-4)]]
  tets := [(0, 1, 2, 3), (1, 2, 3, 4)]

theorem rc5IX_check : rc5IX.check = true := by decide +kernel

theorem rc5IX_region : FilledBy (goldberg5IX (1 / 2)) 12 (parReg !₂[-1, -1, -1] !₂[0, 2, 0] !₂[0, 0, 2] !₂[2, 0, 0]) := by
  refine rc5IX.filledBy rc5IX_check row5IX_link ?_
  rw [rc5IX.region_true rc5IX_check rfl]
  show parReg (framePt false ![(-1), (-1), (-1)]) (framePt false ![0, 2, 0]) (framePt false ![0, 0, 2]) (framePt false ![2, 0, 0]) = _
  have e0 : framePt false ![(-1), (-1), (-1)] = !₂[-1, -1, -1] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e1 : framePt false ![0, 2, 0] = !₂[0, 2, 0] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e2 : framePt false ![0, 0, 2] = !₂[0, 0, 2] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e3 : framePt false ![2, 0, 0] = !₂[2, 0, 0] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  rw [e0, e1, e2, e3]

/-- 5-X: 6 copies fill the parallelepiped -/
def rc5X : RCert where
  hex := false
  corners := row5X.corners
  mots := [⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
    ⟨![![0, 1, 0], ![1, 0, 0], ![0, 0, (-1)]], ![0, 0, 0]⟩,
    ⟨![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], ![0, 0, 0]⟩,
    ⟨![![0, 0, (-1)], ![0, 1, 0], ![1, 0, 0]], ![0, 0, 0]⟩,
    ⟨![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]], ![0, 0, 0]⟩,
    ⟨![![1, 0, 0], ![0, 0, (-1)], ![0, 1, 0]], ![0, 0, 0]⟩]
  par := true
  o := ![0, 0, 0]
  b := ![![1, (-1), 1], ![1, 1, (-1)], ![(-1), 1, 1]]
  normals := [![3, (-3), 2], ![(-1), 0, 1], ![0, (-1), 1], ![2, 3, (-3)], ![1, (-1), 0], ![(-3), 2, 3], ![(-3), 0, (-5)], ![0, (-3), 5], ![(-5), (-3), 0], ![5, 0, (-3)], ![0, (-5), (-3)], ![(-3), 5, 0]]
  tets := [(0, 1, 2, 3), (1, 2, 3, 4)]

theorem rc5X_check : rc5X.check = true := by decide +kernel

theorem rc5X_region : FilledBy (goldberg5X (1 / 4)) 6 (parReg !₂[0, 0, 0] !₂[1, -1, 1] !₂[1, 1, -1] !₂[-1, 1, 1]) := by
  refine rc5X.filledBy rc5X_check row5X_link ?_
  rw [rc5X.region_true rc5X_check rfl]
  show parReg (framePt false ![0, 0, 0]) (framePt false ![1, (-1), 1]) (framePt false ![1, 1, (-1)]) (framePt false ![(-1), 1, 1]) = _
  have e0 : framePt false ![0, 0, 0] = !₂[0, 0, 0] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e1 : framePt false ![1, (-1), 1] = !₂[1, -1, 1] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e2 : framePt false ![1, 1, (-1)] = !₂[1, 1, -1] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e3 : framePt false ![(-1), 1, 1] = !₂[-1, 1, 1] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  rw [e0, e1, e2, e3]

/-- 5-XI: 6 copies fill the triangular prism -/
def rc5XI : RCert where
  hex := true
  corners := row5XI.corners
  mots := [⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
    ⟨![![0, 1, 0], ![1, 0, 0], ![0, 0, (-1)]], ![0, 0, (3 / 2)]⟩,
    ⟨![![(-1), (-1), 0], ![1, 0, 0], ![0, 0, 1]], ![1, 0, (1 / 2)]⟩,
    ⟨![![(-1), (-1), 0], ![0, 1, 0], ![0, 0, (-1)]], ![1, 0, 2]⟩,
    ⟨![![0, 1, 0], ![(-1), (-1), 0], ![0, 0, 1]], ![0, 1, 1]⟩,
    ⟨![![1, 0, 0], ![(-1), (-1), 0], ![0, 0, (-1)]], ![0, 1, (5 / 2)]⟩]
  par := false
  o := ![0, 0, 0]
  b := ![![1, 0, (1 / 2)], ![0, 1, 1], ![0, 0, (3 / 2)]]
  normals := [![(-1), 1, 8], ![2, 1, 2], ![(-1), (-2), 8], ![(-1), 1, 2], ![2, 1, 8], ![1, (-1), 4], ![1, 2, 4], ![(-2), (-1), 4]]
  tets := [(0, 1, 2, 3), (1, 2, 3, 4), (2, 3, 4, 5)]

theorem rc5XI_check : rc5XI.check = true := by decide +kernel

theorem rc5XI_region : FilledBy (goldberg5XI (1 / 2) (1 / 3)) 6 (triPrism !₂[0, 0, 0] !₂[1, 0, 1 / 2] !₂[1 / 2, √3 / 2, 1] !₂[0, 0, 3 / 2]) := by
  refine rc5XI.filledBy rc5XI_check row5XI_link ?_
  rw [rc5XI.region_false rc5XI_check rfl]
  show triPrism (framePt true ![0, 0, 0]) (framePt true ![1, 0, (1 / 2)]) (framePt true ![0, 1, 1]) (framePt true ![0, 0, (3 / 2)]) = _
  have e0 : framePt true ![0, 0, 0] = !₂[0, 0, 0] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e1 : framePt true ![1, 0, (1 / 2)] = !₂[1, 0, 1 / 2] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e2 : framePt true ![0, 1, 1] = !₂[1 / 2, √3 / 2, 1] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e3 : framePt true ![0, 0, (3 / 2)] = !₂[0, 0, 3 / 2] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  rw [e0, e1, e2, e3]

/-- 5-XII: 3 copies fill the triangular prism -/
def rc5XII : RCert where
  hex := true
  corners := row5XII.corners
  mots := [⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
    ⟨![![(-1), (-1), 0], ![1, 0, 0], ![0, 0, 1]], ![1, 0, (3 / 2)]⟩,
    ⟨![![0, 1, 0], ![(-1), (-1), 0], ![0, 0, 1]], ![0, 1, 3]⟩]
  par := false
  o := ![0, 0, 0]
  b := ![![1, 0, (1 / 2)], ![0, 1, 1], ![0, 0, (9 / 2)]]
  normals := [![2, 1, 2], ![(-1), 1, 2], ![4, 3, 2], ![2, 3, 2], ![(-3), 1, 2], ![(-3), (-1), 2], ![(-1), (-4), 2], ![1, (-2), 2]]
  tets := [(0, 1, 2, 3), (1, 2, 3, 4), (2, 3, 4, 5)]

theorem rc5XII_check : rc5XII.check = true := by decide +kernel

theorem rc5XII_region : FilledBy (goldberg5XII (1 / 2) 1) 3 (triPrism !₂[0, 0, 0] !₂[1, 0, 1 / 2] !₂[1 / 2, √3 / 2, 1] !₂[0, 0, 9 / 2]) := by
  refine rc5XII.filledBy rc5XII_check row5XII_link ?_
  rw [rc5XII.region_false rc5XII_check rfl]
  show triPrism (framePt true ![0, 0, 0]) (framePt true ![1, 0, (1 / 2)]) (framePt true ![0, 1, 1]) (framePt true ![0, 0, (9 / 2)]) = _
  have e0 : framePt true ![0, 0, 0] = !₂[0, 0, 0] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e1 : framePt true ![1, 0, (1 / 2)] = !₂[1, 0, 1 / 2] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e2 : framePt true ![0, 1, 1] = !₂[1 / 2, √3 / 2, 1] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e3 : framePt true ![0, 0, (9 / 2)] = !₂[0, 0, 9 / 2] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  rw [e0, e1, e2, e3]

/-- 5-XIII-1: 6 copies fill the triangular prism -/
def rc5XIII1 : RCert where
  hex := true
  corners := row5XIII1.corners
  mots := [⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
    ⟨![![0, 1, 0], ![1, 0, 0], ![0, 0, (-1)]], ![0, 0, (5 / 2)]⟩,
    ⟨![![(-1), (-1), 0], ![1, 0, 0], ![0, 0, 1]], ![1, 0, (3 / 2)]⟩,
    ⟨![![(-1), (-1), 0], ![0, 1, 0], ![0, 0, (-1)]], ![1, 0, 4]⟩,
    ⟨![![0, 1, 0], ![(-1), (-1), 0], ![0, 0, 1]], ![0, 1, 3]⟩,
    ⟨![![1, 0, 0], ![(-1), (-1), 0], ![0, 0, (-1)]], ![0, 1, (11 / 2)]⟩]
  par := false
  o := ![0, 0, 0]
  b := ![![1, 0, (1 / 2)], ![0, 1, 1], ![0, 0, (9 / 2)]]
  normals := [![1, (-1), 12], ![2, 1, 2], ![1, 2, 12], ![(-1), 1, 2], ![(-2), (-1), 12], ![3, 1, 4], ![1, 3, 12], ![1, 3, (-4)], ![3, 1, (-12)], ![(-1), 2, 4], ![(-3), (-2), 12], ![(-3), (-2), (-4)], ![(-1), 2, (-12)], ![(-2), (-3), 4], ![2, (-1), 12], ![2, (-1), (-4)], ![(-2), (-3), (-12)]]
  tets := [(0, 1, 2, 3), (1, 2, 3, 4), (2, 3, 4, 5)]

theorem rc5XIII1_check : rc5XIII1.check = true := by decide +kernel

theorem rc5XIII1_region : FilledBy (goldberg5XIII1 (1 / 2) 1 (1 / 3)) 6 (triPrism !₂[0, 0, 0] !₂[1, 0, 1 / 2] !₂[1 / 2, √3 / 2, 1] !₂[0, 0, 9 / 2]) := by
  refine rc5XIII1.filledBy rc5XIII1_check row5XIII1_link ?_
  rw [rc5XIII1.region_false rc5XIII1_check rfl]
  show triPrism (framePt true ![0, 0, 0]) (framePt true ![1, 0, (1 / 2)]) (framePt true ![0, 1, 1]) (framePt true ![0, 0, (9 / 2)]) = _
  have e0 : framePt true ![0, 0, 0] = !₂[0, 0, 0] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e1 : framePt true ![1, 0, (1 / 2)] = !₂[1, 0, 1 / 2] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e2 : framePt true ![0, 1, 1] = !₂[1 / 2, √3 / 2, 1] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e3 : framePt true ![0, 0, (9 / 2)] = !₂[0, 0, 9 / 2] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  rw [e0, e1, e2, e3]

/-- 5-XIII-0: 6 copies fill the triangular prism -/
def rc5XIII0 : RCert where
  hex := true
  corners := row5XIII0.corners
  mots := [⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
    ⟨![![0, 1, 0], ![1, 0, 0], ![0, 0, (-1)]], ![0, 0, (5 / 2)]⟩,
    ⟨![![(-1), (-1), 0], ![1, 0, 0], ![0, 0, 1]], ![1, 0, (3 / 2)]⟩,
    ⟨![![(-1), (-1), 0], ![0, 1, 0], ![0, 0, (-1)]], ![1, 0, 4]⟩,
    ⟨![![0, 1, 0], ![(-1), (-1), 0], ![0, 0, 1]], ![0, 1, 3]⟩,
    ⟨![![1, 0, 0], ![(-1), (-1), 0], ![0, 0, (-1)]], ![0, 1, (11 / 2)]⟩]
  par := false
  o := ![0, 0, 0]
  b := ![![1, 0, (1 / 2)], ![0, 1, 1], ![0, 0, (9 / 2)]]
  normals := [![(-1), 1, 4], ![2, 1, 2], ![(-1), (-2), 4], ![(-1), 1, 2], ![2, 1, 4], ![3, 1, 4], ![1, 3, (-4)], ![(-1), 2, 4], ![(-3), (-2), (-4)], ![(-2), (-3), 4], ![2, (-1), (-4)]]
  tets := [(0, 1, 2, 3), (1, 2, 3, 4)]

theorem rc5XIII0_check : rc5XIII0.check = true := by decide +kernel

theorem rc5XIII0_region : FilledBy (goldberg5XIII0 (1 / 2) 1) 6 (triPrism !₂[0, 0, 0] !₂[1, 0, 1 / 2] !₂[1 / 2, √3 / 2, 1] !₂[0, 0, 9 / 2]) := by
  refine rc5XIII0.filledBy rc5XIII0_check row5XIII0_link ?_
  rw [rc5XIII0.region_false rc5XIII0_check rfl]
  show triPrism (framePt true ![0, 0, 0]) (framePt true ![1, 0, (1 / 2)]) (framePt true ![0, 1, 1]) (framePt true ![0, 0, (9 / 2)]) = _
  have e0 : framePt true ![0, 0, 0] = !₂[0, 0, 0] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e1 : framePt true ![1, 0, (1 / 2)] = !₂[1, 0, 1 / 2] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e2 : framePt true ![0, 1, 1] = !₂[1 / 2, √3 / 2, 1] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e3 : framePt true ![0, 0, (9 / 2)] = !₂[0, 0, 9 / 2] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  rw [e0, e1, e2, e3]

/-- 5-XIV-1: 3 copies fill the triangular prism -/
def rc5XIV1 : RCert where
  hex := true
  corners := row5XIV1.corners
  mots := [⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
    ⟨![![0, 1, 0], ![(-1), (-1), 0], ![0, 0, 1]], ![0, 1, (11 / 6)]⟩,
    ⟨![![(-1), (-1), 0], ![1, 0, 0], ![0, 0, 1]], ![1, 0, (11 / 3)]⟩]
  par := false
  o := ![0, 0, 0]
  b := ![![1, 0, (1 / 2)], ![0, 1, (3 / 2)], ![0, 0, (11 / 2)]]
  normals := [![(-2), 1, 2], ![3, 2, 2], ![11, 5, 6], ![(-6), 5, 6], ![(-6), (-11), 6], ![11, 6, 6], ![(-5), 6, 6], ![(-5), (-11), 6]]
  tets := [(0, 1, 2, 3), (1, 2, 3, 4), (2, 3, 4, 5)]

theorem rc5XIV1_check : rc5XIV1.check = true := by decide +kernel

theorem rc5XIV1_region : FilledBy (goldberg5XIV1 (1 / 2) 1 (1 / 3)) 3 (triPrism !₂[0, 0, 0] !₂[1, 0, 1 / 2] !₂[1 / 2, √3 / 2, 3 / 2] !₂[0, 0, 11 / 2]) := by
  refine rc5XIV1.filledBy rc5XIV1_check row5XIV1_link ?_
  rw [rc5XIV1.region_false rc5XIV1_check rfl]
  show triPrism (framePt true ![0, 0, 0]) (framePt true ![1, 0, (1 / 2)]) (framePt true ![0, 1, (3 / 2)]) (framePt true ![0, 0, (11 / 2)]) = _
  have e0 : framePt true ![0, 0, 0] = !₂[0, 0, 0] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e1 : framePt true ![1, 0, (1 / 2)] = !₂[1, 0, 1 / 2] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e2 : framePt true ![0, 1, (3 / 2)] = !₂[1 / 2, √3 / 2, 3 / 2] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e3 : framePt true ![0, 0, (11 / 2)] = !₂[0, 0, 11 / 2] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  rw [e0, e1, e2, e3]

/-- 5-XIV-0: 3 copies fill the triangular prism -/
def rc5XIV0 : RCert where
  hex := true
  corners := row5XIV0.corners
  mots := [⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
    ⟨![![0, 1, 0], ![(-1), (-1), 0], ![0, 0, 1]], ![0, 1, (3 / 2)]⟩,
    ⟨![![(-1), (-1), 0], ![1, 0, 0], ![0, 0, 1]], ![1, 0, 3]⟩]
  par := false
  o := ![0, 0, 0]
  b := ![![1, 0, (1 / 2)], ![0, 1, (3 / 2)], ![0, 0, (9 / 2)]]
  normals := [![(-2), 1, 2], ![3, 2, 2], ![3, 1, 2], ![(-2), (-3), 2], ![(-1), 2, 2]]
  tets := [(0, 1, 2, 3), (1, 2, 3, 4)]

theorem rc5XIV0_check : rc5XIV0.check = true := by decide +kernel

theorem rc5XIV0_region : FilledBy (goldberg5XIV0 (1 / 2) 1) 3 (triPrism !₂[0, 0, 0] !₂[1, 0, 1 / 2] !₂[1 / 2, √3 / 2, 3 / 2] !₂[0, 0, 9 / 2]) := by
  refine rc5XIV0.filledBy rc5XIV0_check row5XIV0_link ?_
  rw [rc5XIV0.region_false rc5XIV0_check rfl]
  show triPrism (framePt true ![0, 0, 0]) (framePt true ![1, 0, (1 / 2)]) (framePt true ![0, 1, (3 / 2)]) (framePt true ![0, 0, (9 / 2)]) = _
  have e0 : framePt true ![0, 0, 0] = !₂[0, 0, 0] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e1 : framePt true ![1, 0, (1 / 2)] = !₂[1, 0, 1 / 2] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e2 : framePt true ![0, 1, (3 / 2)] = !₂[1 / 2, √3 / 2, 3 / 2] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  have e3 : framePt true ![0, 0, (9 / 2)] = !₂[0, 0, 9 / 2] := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf
  rw [e0, e1, e2, e3]

theorem regions_filled : ∀ x ∈ goldbergRegions, FilledBy x.2.1 x.2.2.1 x.2.2.2 := by
  intro x hx
  simp only [goldbergRegions, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rc5I_region
  · exact rc5II1_region
  · exact rc5II0_region
  · exact rc5III_region
  · exact rc5IV_region
  · exact rc5VIII1_region
  · exact rc5VIII0_region
  · exact rc5IX_region
  · exact rc5X_region
  · exact rc5XI_region
  · exact rc5XII_region
  · exact rc5XIII1_region
  · exact rc5XIII0_region
  · exact rc5XIV1_region
  · exact rc5XIV0_region

/-- controls: the 5-IV certificate with one copy left out, and with one copy twice, fails -/
theorem rc5IV_drop_fails : ({ rc5IV with mots := rc5IV.mots.take 2 } : RCert).check = false := by decide +kernel

theorem rc5IV_dup_fails : ({ rc5IV with mots := rc5IV.mots ++ rc5IV.mots.take 1 } : RCert).check = false := by
  decide +kernel

end GoldbergRevisited
