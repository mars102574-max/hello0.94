import Direct300.Schedule

namespace Direct300.S5977

def slice : Slice := ⟨20893973867, 20897310757, 69583059934, 69594703880, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208556 := by decide +kernel

def plan : Schedule 20893973867 20897310757 69583059934 69594703880 :=
  .leaf slice bounds.1

end Direct300.S5977
