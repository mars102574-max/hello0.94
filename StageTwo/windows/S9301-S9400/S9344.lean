import Direct300.Schedule

namespace Direct300.S9344

def slice : Slice := ⟨32013451833, 32016725026, 108788237582, 108799881533, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204575 := by decide +kernel

def plan : Schedule 32013451833 32016725026 108788237582 108799881533 :=
  .leaf slice bounds.1

end Direct300.S9344
