import Direct300.Schedule

namespace Direct300.S1537

def slice : Slice := ⟨5723354948, 5726901572, 17880920465, 17892565475, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221664 := by decide +kernel

def plan : Schedule 5723354948 5726901572 17880920465 17892565475 :=
  .leaf slice bounds.1

end Direct300.S1537
