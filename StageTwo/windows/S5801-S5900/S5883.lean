import Direct300.Schedule

namespace Direct300.S5883

def slice : Slice := ⟨20580197000, 20583536195, 68488528689, 68500172639, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208700 := by decide +kernel

def plan : Schedule 20580197000 20583536195 68488528689 68500172639 :=
  .leaf slice bounds.1

end Direct300.S5883
