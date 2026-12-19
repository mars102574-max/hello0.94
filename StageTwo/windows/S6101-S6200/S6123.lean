import Direct300.Schedule

namespace Direct300.S6123

def slice : Slice := ⟨21380904873, 21384238261, 71283076547, 71294720495, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208337 := by decide +kernel

def plan : Schedule 21380904873 21384238261 71283076547 71294720495 :=
  .leaf slice bounds.1

end Direct300.S6123
