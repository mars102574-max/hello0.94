import Direct300.Schedule

namespace Direct300.S8596

def slice : Slice := ⟨29560782606, 29564067513, 100078563426, 100090207377, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205307 := by decide +kernel

def plan : Schedule 29560782606 29564067513 100078563426 100090207377 :=
  .leaf slice bounds.1

end Direct300.S8596
