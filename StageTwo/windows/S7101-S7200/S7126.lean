import Direct300.Schedule

namespace Direct300.S7126

def slice : Slice := ⟨24713045700, 24716357237, 82961957801, 82973601748, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206972 := by decide +kernel

def plan : Schedule 24713045700 24716357237 82961957801 82973601748 :=
  .leaf slice bounds.1

end Direct300.S7126
