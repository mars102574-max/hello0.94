import Direct300.Schedule

namespace Direct300.S5467

def slice : Slice := ⟨19188890170, 19192240067, 63644645735, 63656289687, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209369 := by decide +kernel

def plan : Schedule 19188890170 19192240067 63644645735 63656289687 :=
  .leaf slice bounds.1

end Direct300.S5467
