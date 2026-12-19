import Direct300.Schedule

namespace Direct300.S6876

def slice : Slice := ⟨23884523037, 23887839694, 80050970447, 80062614399, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207292 := by decide +kernel

def plan : Schedule 23884523037 23887839694 80050970447 80062614399 :=
  .leaf slice bounds.1

end Direct300.S6876
