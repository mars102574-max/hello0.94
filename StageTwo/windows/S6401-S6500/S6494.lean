import Direct300.Schedule

namespace Direct300.S6494

def slice : Slice := ⟨22616001413, 22619326294, 75602981776, 75614625724, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207806 := by decide +kernel

def plan : Schedule 22616001413 22619326294 75602981776 75614625724 :=
  .leaf slice bounds.1

end Direct300.S6494
