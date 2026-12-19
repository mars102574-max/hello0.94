import Direct300.Schedule

namespace Direct300.S6342

def slice : Slice := ⟨22110358912, 22113687214, 73833101465, 73844745416, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208019 := by decide +kernel

def plan : Schedule 22110358912 22113687214 73833101465 73844745416 :=
  .leaf slice bounds.1

end Direct300.S6342
