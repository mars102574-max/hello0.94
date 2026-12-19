import Direct300.Schedule

namespace Direct300.S4367

def slice : Slice := ⟨15486466577, 15489849984, 50836297151, 50847942159, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211463 := by decide +kernel

def plan : Schedule 15486466577 15489849984 50836297151 50847942159 :=
  .leaf slice bounds.1

end Direct300.S4367
