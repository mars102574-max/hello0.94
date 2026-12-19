import Direct300.Schedule

namespace Direct300.S4036

def slice : Slice := ⟨14364627098, 14368022310, 46981799027, 46993444037, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212201 := by decide +kernel

def plan : Schedule 14364627098 14368022310 46981799027 46993444037 :=
  .leaf slice bounds.1

end Direct300.S4036
