import Direct300.Schedule

namespace Direct300.S4599

def slice : Slice := ⟨16270448266, 16273823658, 53537697653, 53549341602, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210962 := by decide +kernel

def plan : Schedule 16270448266 16273823658 53537697653 53549341602 :=
  .leaf slice bounds.1

end Direct300.S4599
