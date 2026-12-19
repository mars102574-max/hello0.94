import Direct300.Schedule

namespace Direct300.S4908

def slice : Slice := ⟨17311943281, 17315309040, 57135678017, 57147321969, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210360 := by decide +kernel

def plan : Schedule 17311943281 17315309040 57135678017 57147321969 :=
  .leaf slice bounds.1

end Direct300.S4908
