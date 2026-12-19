import Direct300.Schedule

namespace Direct300.S4909

def slice : Slice := ⟨17315309040, 17318674768, 57147321969, 57158965917, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210358 := by decide +kernel

def plan : Schedule 17315309040 17318674768 57147321969 57158965917 :=
  .leaf slice bounds.1

end Direct300.S4909
