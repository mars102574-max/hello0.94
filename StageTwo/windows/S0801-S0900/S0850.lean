import Direct300.Schedule

namespace Direct300.S0850

def slice : Slice := ⟨3257621809, 3261263909, 9885284684, 9896916654, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227632 := by decide +kernel

def plan : Schedule 3257621809 3261263909 9885284684 9896916654 :=
  .leaf slice bounds.1

end Direct300.S0850
