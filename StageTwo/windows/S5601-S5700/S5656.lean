import Direct300.Schedule

namespace Direct300.S5656

def slice : Slice := ⟨19821550731, 19824895660, 65845352173, 65856996123, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209059 := by decide +kernel

def plan : Schedule 19821550731 19824895660 65845352173 65856996123 :=
  .leaf slice bounds.1

end Direct300.S5656
