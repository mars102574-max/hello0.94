import Direct300.Schedule

namespace Direct300.S4765

def slice : Slice := ⟨16830326602, 16833696734, 55470593251, 55482237201, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210634 := by decide +kernel

def plan : Schedule 16830326602 16833696734 55470593251 55482237201 :=
  .leaf slice bounds.1

end Direct300.S4765
