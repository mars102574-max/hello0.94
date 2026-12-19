import Direct300.Schedule

namespace Direct300.S7356

def slice : Slice := ⟨25474176455, 25477483452, 85640066163, 85651710111, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206688 := by decide +kernel

def plan : Schedule 25474176455 25477483452 85640066163 85651710111 :=
  .leaf slice bounds.1

end Direct300.S7356
