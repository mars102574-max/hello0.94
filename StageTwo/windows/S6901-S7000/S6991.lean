import Direct300.Schedule

namespace Direct300.S6991

def slice : Slice := ⟨24265802490, 24269116767, 81390024629, 81401668578, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207143 := by decide +kernel

def plan : Schedule 24265802490 24269116767 81390024629 81401668578 :=
  .leaf slice bounds.1

end Direct300.S6991
