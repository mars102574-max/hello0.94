import Direct300.Schedule

namespace Direct300.S9081

def slice : Slice := ⟨31152076885, 31155354077, 105725878888, 105737522837, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204825 := by decide +kernel

def plan : Schedule 31152076885 31155354077 105725878888 105737522837 :=
  .leaf slice bounds.1

end Direct300.S9081
