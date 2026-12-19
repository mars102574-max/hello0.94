import Direct300.Schedule

namespace Direct300.S7811

def slice : Slice := ⟨26976899388, 26980197841, 90938063141, 90949707093, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206154 := by decide +kernel

def plan : Schedule 26976899388 26980197841 90938063141 90949707093 :=
  .leaf slice bounds.1

end Direct300.S7811
