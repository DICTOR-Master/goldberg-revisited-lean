module

public import GoldbergRevisited.DirectPenta
/-! Failing controls for Proposition 4 (directly congruent copies): perturbed claims, each "proved" the way the true
statement is proved. Every `example` below must be REJECTED (six errors). Run: `lake env lean checks/DirectControl.lean`. -/
open GoldbergRevisited

-- the 5-I prism and its point reflection (a valid tiling certificate) claimed to use proper motions only
example : d5iPointCert.properOK = true := by decide +kernel

-- the prism tiling of the entry (the prism and its point reflection) claimed direct
example : prismCert.properOK = true := by decide +kernel

-- the mirror image of the 5-I representative, placed by the proper motions of the 5-I certificate, claimed a tiling
example : d5iMirrorCert.check = true := by decide +kernel

-- the reflection in the plane z = 0 claimed proper (determinant 1)
example : idet (isoR mirZ mirZ_ortho 0) = 1 := by rw [idet_isoR]; simp [rdet, mirZ]

-- the half-turn about the z-axis claimed to be a reflection (determinant -1)
example : idet (isoR halfTurnZ halfTurnZ_ortho 0) = -1 := by rw [idet_isoR]; simp [rdet, halfTurnZ]

-- the tiling of the point-reflection certificate claimed direct
example : FillsSpaceDirect d5iPointCert.piece := Cert.fillsSpaceDirect d5iPointCert_check (by decide +kernel)
