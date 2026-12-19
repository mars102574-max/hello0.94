import Direct300.Schedule

namespace Direct300.S7699

def slice : Slice := ⟨26607357081, 26610657585, 89633940810, 89645584758, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206282 := by decide +kernel

def plan : Schedule 26607357081 26610657585 89633940810 89645584758 :=
  .leaf slice bounds.1

end Direct300.S7699
