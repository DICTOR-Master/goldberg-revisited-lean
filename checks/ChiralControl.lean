module

public import GoldbergRevisited.ChiralPenta
/-! Failing controls for the chirality part of Proposition 4: changed claims, each "proved" the way the true
statement is proved. Every `example` below must be REJECTED (six errors). Run: `lake env lean checks/ChiralControl.lean`.
The library proves that the first five evaluate to `false` (`chk_5VII_fails`, `chk_5IRight_fails`, `chk_5IX_wide_fails`,
`nzI_root_fails`, `extI_zero_fails` in `ChiralPenta`). -/
open GoldbergRevisited

-- the search claimed to pass for the achiral 5-VII (its mirror y = 0 is a corner map reversing the orientation)
example : chk6 (.bnd 0 1) (dT gE cp5VIIc) (oT cp5VIIc) = true := by decide +kernel

-- the search claimed to pass for a right prism of 5-I (achiral: the mirror half-way up)
example : chk6 (.bnd 0 1) (dT gE cp5IRight) (oT cp5IRight) = true := by decide +kernel

-- the 5-IX search on the interval 0 < a < 2, which contains the achiral member a = 1
example : chk5 (.bnd 0 2) (dT gE cp5IXa) (oT cp5IXa) = true := by decide +kernel

-- the interval sign test claimed for t - 1 on 0 < t < 2 (it vanishes at t = 1)
example : nzI (.bnd 0 2) [-1, 1] = true := by decide +kernel

-- extremality claimed with the zero functional for every corner of 5-I
example : extI (.bnd 0 1) cp5I (fun _ => ![[0], [0], [0]]) = true := by decide +kernel

-- 5-IX claimed chiral at a = 1
example : Chiral (goldberg5IX 1) := g5IX_chiral 1 (by norm_num) (by norm_num) (by norm_num)
