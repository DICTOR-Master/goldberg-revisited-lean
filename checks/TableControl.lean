module

public import GoldbergRevisited.RegionCerts
/-! Failing controls for Theorem 2 (Goldberg's Table II) and Goldberg's counts: wrong claims, each "proved" the way the
true statements are proved. Every `example` below must be REJECTED (eight errors).
Run: `lake env lean checks/TableControl.lean`. -/
open GoldbergRevisited Real

-- a misprinted length (5-XII, column DE: printed `c`, the length of AB) claimed to hold
example : row5XII.holds (true, 3) := by
  show row5XII.len 3 = row5XII.len 0
  rw [row5XII_l0, row5XII_l3] <;> (try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)

-- a misprinted angle (5-VIII-0, column AB: printed `π/2`) claimed to hold
example : row5VIII0.holds (false, 0) := by
  show row5VIII0.ang 0 = ((1 / 2 : ℚ) : ℝ) * π
  push_cast
  linarith [row5VIII0_f2, row5VIII0_f3, row5VIII0_f4, row5VIII0_f5, row5VIII0_f6, row5VIII0_f7]

-- the printed angle sum of 5-VIII-0 (`48π/12`) claimed right
example : row5VIII0.angleSum = 48 * π / 12 := by
  show row5VIII0.ang 0 + (row5VIII0.ang 1 + (row5VIII0.ang 2 + (row5VIII0.ang 3 + (row5VIII0.ang 4 +
    (row5VIII0.ang 5 + (row5VIII0.ang 6 + (row5VIII0.ang 7 + (0)))))))) = 48 * π / 12
  linarith [row5VIII0_f2, row5VIII0_f3, row5VIII0_f4, row5VIII0_f5, row5VIII0_f6, row5VIII0_f7]

-- the uncertain length of 5-VI-0 read as printed (`3/2`) claimed to be the length of the construction
example : row5VI0.len 0 = 3 / 2 := by
  rw [row5VI0_l0]; push_cast; ring_nf

-- two different angles of 5-I (columns AB and BC) claimed equal by the rational test
example : row5I.ang 0 = row5I.ang 1 := by
  rw [row5I_a0, row5I_a1]; exact arccos_eq_of (by decide +kernel)

-- one disagreement fewer
example : goldbergDisagreements.length = 24 := by decide

-- Goldberg's count for 5-IV with one copy left out: the volumes no longer fill the rhombohedron
example : ({ rc5IV with mots := rc5IV.mots.take 2 } : RCert).check = true := by decide +kernel

-- one copy more for 5-IV (the first copy twice): the copies overlap
example : ({ rc5IV with mots := rc5IV.mots ++ rc5IV.mots.take 1 } : RCert).check = true := by decide +kernel
