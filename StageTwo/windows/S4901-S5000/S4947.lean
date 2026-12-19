import Direct300.Schedule

namespace Direct300.S4947

def slice : Slice := ⟨17443185611, 17446550201, 57589792044, 57601435995, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210287 := by decide +kernel

def plan : Schedule 17443185611 17446550201 57589792044 57601435995 :=
  .leaf slice bounds.1

end Direct300.S4947
