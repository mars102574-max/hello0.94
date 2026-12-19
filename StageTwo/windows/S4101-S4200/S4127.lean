import Direct300.Schedule

namespace Direct300.S4127

def slice : Slice := ⟨14673440133, 14676831997, 48041494889, 48053139896, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211992 := by decide +kernel

def plan : Schedule 14673440133 14676831997 48041494889 48053139896 :=
  .leaf slice bounds.1

end Direct300.S4127
