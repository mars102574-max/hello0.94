import Direct300.Schedule

namespace Direct300.S4488

def slice : Slice := ⟨15895577169, 15898956195, 52245219266, 52256863218, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 211190 := by decide +kernel

def plan : Schedule 15895577169 15898956195 52245219266 52256863218 :=
  .leaf slice bounds.1

end Direct300.S4488
