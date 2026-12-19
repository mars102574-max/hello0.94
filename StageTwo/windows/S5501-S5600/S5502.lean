import Direct300.Schedule

namespace Direct300.S5502

def slice : Slice := ⟨19306120648, 19309469611, 64052183965, 64063827915, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209311 := by decide +kernel

def plan : Schedule 19306120648 19309469611 64052183965 64063827915 :=
  .leaf slice bounds.1

end Direct300.S5502
