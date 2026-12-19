import Direct300.Schedule

namespace Direct300.S5821

def slice : Slice := ⟨20373118433, 20376459170, 67766603824, 67778247775, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208797 := by decide +kernel

def plan : Schedule 20373118433 20376459170 67766603824 67778247775 :=
  .leaf slice bounds.1

end Direct300.S5821
