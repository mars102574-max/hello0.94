import Direct300.Schedule

namespace Direct300.S6319

def slice : Slice := ⟨22033801681, 22037130508, 73565290630, 73576934580, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208052 := by decide +kernel

def plan : Schedule 22033801681 22037130508 73565290630 73576934580 :=
  .leaf slice bounds.1

end Direct300.S6319
