module

public import Solution
/-! The axioms of the theorems of Theorem 2 (Goldberg's Table II) and of Goldberg's counts: each must depend only on
`propext`, `Classical.choice` and `Quot.sound`. Run: `lake env lean checks/TableAxioms.lean`. -/

#print axioms GoldbergRevisited.goldbergTable_pieces
#print axioms GoldbergRevisited.goldbergTable_edges
#print axioms GoldbergRevisited.goldbergTable_cells
#print axioms GoldbergRevisited.goldbergTable_counts
#print axioms GoldbergRevisited.goldbergTable_sums
#print axioms GoldbergRevisited.goldberg5VIII0_angleSum
#print axioms GoldbergRevisited.goldberg5VI0_radicals
#print axioms GoldbergRevisited.goldberg5I_lateral
#print axioms GoldbergRevisited.goldbergRegions_filled
