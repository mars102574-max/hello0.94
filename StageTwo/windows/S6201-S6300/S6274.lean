import Direct300.Schedule

namespace Direct300.S6274

def slice : Slice := ⟨21883980738, 21887310599, 73041312904, 73052956857, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 208117 := by decide +kernel

def plan : Schedule 21883980738 21887310599 73041312904 73052956857 :=
  .leaf slice bounds.1

end Direct300.S6274
