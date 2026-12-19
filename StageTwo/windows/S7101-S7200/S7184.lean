import Direct300.Schedule

namespace Direct300.S7184

def slice : Slice := ⟨24905081770, 24908392147, 83637306868, 83648950813, 11643945⟩

theorem bounds : slice.Valid ∧ slice.pages = 206899 := by decide +kernel

def plan : Schedule 24905081770 24908392147 83637306868 83648950813 :=
  .leaf slice bounds.1

end Direct300.S7184
