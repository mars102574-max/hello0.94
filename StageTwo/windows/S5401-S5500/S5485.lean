import Direct300.Schedule

namespace Direct300.S5485

def slice : Slice := ⟨19249184213, 19252533628, 63854236825, 63865880773, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209339 := by decide +kernel

def plan : Schedule 19249184213 19252533628 63854236825 63865880773 :=
  .leaf slice bounds.1

end Direct300.S5485
