import Direct300.Schedule

namespace Direct300.S1569

def slice : Slice := ⟨5836794482, 5840337736, 18253560769, 18265205779, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221454 := by decide +kernel

def plan : Schedule 5836794482 5840337736 18253560769 18265205779 :=
  .leaf slice bounds.1

end Direct300.S1569
