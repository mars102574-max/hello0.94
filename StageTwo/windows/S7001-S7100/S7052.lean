import Direct300.Schedule

namespace Direct300.S7052

def slice : Slice := ⟨24467935982, 24471249015, 82100305542, 82111949495, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 207065 := by decide +kernel

def plan : Schedule 24467935982 24471249015 82100305542 82111949495 :=
  .leaf slice bounds.1

end Direct300.S7052
