import Direct300.Schedule

namespace Direct300.S4821

def slice : Slice := ⟨17019006337, 17022374740, 56122654419, 56134298371, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210526 := by decide +kernel

def plan : Schedule 17019006337 17022374740 56122654419 56134298371 :=
  .leaf slice bounds.1

end Direct300.S4821
