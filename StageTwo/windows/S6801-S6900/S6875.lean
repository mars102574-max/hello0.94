import Direct300.Schedule

namespace Direct300.S6875

def slice : Slice := ⟨23881206360, 23884523037, 80039326499, 80050970447, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207293 := by decide +kernel

def plan : Schedule 23881206360 23884523037 80039326499 80050970447 :=
  .leaf slice bounds.1

end Direct300.S6875
