import Direct300.Schedule

namespace Direct300.S4619

def slice : Slice := ⟨16337949978, 16341324725, 53770576641, 53782220589, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210922 := by decide +kernel

def plan : Schedule 16337949978 16341324725 53770576641 53782220589 :=
  .leaf slice bounds.1

end Direct300.S4619
