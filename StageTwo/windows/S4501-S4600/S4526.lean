import Direct300.Schedule

namespace Direct300.S4526

def slice : Slice := ⟨16023956888, 16027334659, 52687689344, 52699333295, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211111 := by decide +kernel

def plan : Schedule 16023956888 16027334659 52687689344 52699333295 :=
  .leaf slice bounds.1

end Direct300.S4526
