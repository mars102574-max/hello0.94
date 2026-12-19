import Direct300.Schedule

namespace Direct300.S8595

def slice : Slice := ⟨29557497683, 29560782606, 100066919478, 100078563426, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205308 := by decide +kernel

def plan : Schedule 29557497683 29560782606 100066919478 100078563426 :=
  .leaf slice bounds.1

end Direct300.S8595
