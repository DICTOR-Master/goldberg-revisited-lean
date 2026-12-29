module

public import Solution
/-! The axioms of the theorems on the Dehn invariants and on the chirality of every member (Proposition 4): each must
depend only on `propext`, `Classical.choice` and `Quot.sound`. Run: `lake env lean checks/DehnChiralAxioms.lean`. -/

#print axioms GoldbergRevisited.periodicTiling_dehnSet
#print axioms GoldbergRevisited.goldbergPentahedra_dehnSet
#print axioms GoldbergRevisited.goldbergPentahedra_chiral
#print axioms GoldbergRevisited.goldberg5I_achiral_iff
#print axioms GoldbergRevisited.goldberg5I_achiral_apex
#print axioms GoldbergRevisited.goldbergPentahedra_ends
