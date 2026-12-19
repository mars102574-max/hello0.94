import Direct300.Schedule

namespace Direct300.S5242

def slice : Slice := ⟨18434472355, 18437828415, 61024757118, 61036401070, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209754 := by decide +kernel

def plan : Schedule 18434472355 18437828415 61024757118 61036401070 :=
  .leaf slice bounds.1

end Direct300.S5242
