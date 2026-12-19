import Direct300.Schedule

namespace Direct300.S7658

def slice : Slice := ⟨26472020461, 26475321725, 89156538883, 89168182834, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206329 := by decide +kernel

def plan : Schedule 26472020461 26475321725 89156538883 89168182834 :=
  .leaf slice bounds.1

end Direct300.S7658
