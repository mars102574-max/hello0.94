import Direct300.Schedule

namespace Direct300.S6273

def slice : Slice := ⟨21880650855, 21883980738, 73029668957, 73041312904, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208118 := by decide +kernel

def plan : Schedule 21880650855 21883980738 73029668957 73041312904 :=
  .leaf slice bounds.1

end Direct300.S6273
