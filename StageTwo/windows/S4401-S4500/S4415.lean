import Direct300.Schedule

namespace Direct300.S4415

def slice : Slice := ⟨15648818175, 15652199644, 51395210959, 51406854910, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211342 := by decide +kernel

def plan : Schedule 15648818175 15652199644 51395210959 51406854910 :=
  .leaf slice bounds.1

end Direct300.S4415
