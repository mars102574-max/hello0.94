import Direct300.Schedule

namespace Direct300.S1567

def slice : Slice := ⟨5829707661, 5833251123, 18230270749, 18241915757, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 221467 := by decide +kernel

def plan : Schedule 5829707661 5833251123 18230270749 18241915757 :=
  .leaf slice bounds.1

end Direct300.S1567
