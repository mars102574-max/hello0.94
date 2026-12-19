import Direct300.Schedule

namespace Direct300.S0934

def slice : Slice := ⟨3562875279, 3566501204, 10862370131, 10874002102, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 226621 := by decide +kernel

def plan : Schedule 3562875279 3566501204 10862370131 10874002102 :=
  .leaf slice bounds.1

end Direct300.S0934
