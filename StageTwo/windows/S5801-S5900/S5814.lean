import Direct300.Schedule

namespace Direct300.S5814

def slice : Slice := ⟨20349732574, 20353073486, 67685096178, 67696740128, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208807 := by decide +kernel

def plan : Schedule 20349732574 20353073486 67685096178 67696740128 :=
  .leaf slice bounds.1

end Direct300.S5814
