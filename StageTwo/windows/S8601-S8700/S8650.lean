import Direct300.Schedule

namespace Direct300.S8650

def slice : Slice := ⟨29738144172, 29741428196, 100707336696, 100718980642, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205252 := by decide +kernel

def plan : Schedule 29738144172 29741428196 100707336696 100718980642 :=
  .leaf slice bounds.1

end Direct300.S8650
