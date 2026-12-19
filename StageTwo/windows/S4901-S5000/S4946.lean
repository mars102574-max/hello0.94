import Direct300.Schedule

namespace Direct300.S4946

def slice : Slice := ⟨17439820992, 17443185611, 57578148096, 57589792044, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210289 := by decide +kernel

def plan : Schedule 17439820992 17443185611 57578148096 57589792044 :=
  .leaf slice bounds.1

end Direct300.S4946
