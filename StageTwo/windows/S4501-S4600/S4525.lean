import Direct300.Schedule

namespace Direct300.S4525

def slice : Slice := ⟨16020579085, 16023956888, 52676045397, 52687689344, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 211113 := by decide +kernel

def plan : Schedule 16020579085 16023956888 52676045397 52687689344 :=
  .leaf slice bounds.1

end Direct300.S4525
