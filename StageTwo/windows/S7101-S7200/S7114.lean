import Direct300.Schedule

namespace Direct300.S7114

def slice : Slice := ⟨24673305683, 24676617461, 82822230408, 82833874355, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206987 := by decide +kernel

def plan : Schedule 24673305683 24676617461 82822230408 82833874355 :=
  .leaf slice bounds.1

end Direct300.S7114
