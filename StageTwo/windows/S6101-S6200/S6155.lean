import Direct300.Schedule

namespace Direct300.S6155

def slice : Slice := ⟨21487561580, 21490894213, 71655682927, 71667326877, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208290 := by decide +kernel

def plan : Schedule 21487561580 21490894213 71655682927 71667326877 :=
  .leaf slice bounds.1

end Direct300.S6155
