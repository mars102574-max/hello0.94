import Direct300.Schedule

namespace Direct300.S5012

def slice : Slice := ⟨17661822135, 17665184798, 58346648756, 58358292704, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210167 := by decide +kernel

def plan : Schedule 17661822135 17665184798 58346648756 58358292704 :=
  .leaf slice bounds.1

end Direct300.S5012
