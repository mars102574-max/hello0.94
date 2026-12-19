import Direct300.Schedule

namespace Direct300.S6122

def slice : Slice := ⟨21377571460, 21380904873, 71271432594, 71283076547, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 208339 := by decide +kernel

def plan : Schedule 21377571460 21380904873 71271432594 71283076547 :=
  .leaf slice bounds.1

end Direct300.S6122
