import Direct300.Schedule

namespace Direct300.S4438

def slice : Slice := ⟨15726583427, 15729964122, 51663021796, 51674665748, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 211294 := by decide +kernel

def plan : Schedule 15726583427 15729964122 51663021796 51674665748 :=
  .leaf slice bounds.1

end Direct300.S4438
