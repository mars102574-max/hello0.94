import Direct300.Schedule

namespace Direct300.S5586

def slice : Slice := ⟨19587341309, 19590688057, 65030275714, 65041919666, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209172 := by decide +kernel

def plan : Schedule 19587341309 19590688057 65030275714 65041919666 :=
  .leaf slice bounds.1

end Direct300.S5586
