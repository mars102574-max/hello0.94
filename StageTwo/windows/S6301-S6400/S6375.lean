import Direct300.Schedule

namespace Direct300.S6375

def slice : Slice := ⟨22220180848, 22223508399, 74217351796, 74228995744, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207972 := by decide +kernel

def plan : Schedule 22220180848 22223508399 74217351796 74228995744 :=
  .leaf slice bounds.1

end Direct300.S6375
