import Direct300.Schedule

namespace Direct300.S4717

def slice : Slice := ⟨16668523568, 16671895201, 54911683680, 54923327632, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210728 := by decide +kernel

def plan : Schedule 16668523568 16671895201 54911683680 54923327632 :=
  .leaf slice bounds.1

end Direct300.S4717
