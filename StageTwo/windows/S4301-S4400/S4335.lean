import Direct300.Schedule

namespace Direct300.S4335

def slice : Slice := ⟨15378179452, 15381563957, 50463656848, 50475301856, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211532 := by decide +kernel

def plan : Schedule 15378179452 15381563957 50463656848 50475301856 :=
  .leaf slice bounds.1

end Direct300.S4335
