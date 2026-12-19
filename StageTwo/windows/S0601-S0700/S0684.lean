import Direct300.Schedule

namespace Direct300.S0684

def slice : Slice := ⟨2649998286, 2653678219, 7954377726, 7966009696, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 229996 := by decide +kernel

def plan : Schedule 2649998286 2653678219 7954377726 7966009696 :=
  .leaf slice bounds.1

end Direct300.S0684
