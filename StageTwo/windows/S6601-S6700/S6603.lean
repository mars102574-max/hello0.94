import Direct300.Schedule

namespace Direct300.S6603

def slice : Slice := ⟨22978283538, 22981606020, 76872172261, 76883816210, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207656 := by decide +kernel

def plan : Schedule 22978283538 22981606020 76872172261 76883816210 :=
  .leaf slice bounds.1

end Direct300.S6603
