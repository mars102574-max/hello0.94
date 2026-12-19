import Direct300.Schedule

namespace Direct300.S9224

def slice : Slice := ⟨31620559445, 31623834447, 107390963655, 107402607603, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204688 := by decide +kernel

def plan : Schedule 31620559445 31623834447 107390963655 107402607603 :=
  .leaf slice bounds.1

end Direct300.S9224
