import Direct300.Schedule

namespace Direct300.S1568

def slice : Slice := ⟨5833251123, 5836794482, 18241915757, 18253560769, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 221460 := by decide +kernel

def plan : Schedule 5833251123 5836794482 18241915757 18253560769 :=
  .leaf slice bounds.1

end Direct300.S1568
