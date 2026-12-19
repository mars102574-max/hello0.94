import Direct300.Schedule

namespace Direct300.S8657

def slice : Slice := ⟨29761132003, 29764415914, 100788844339, 100800488288, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205245 := by decide +kernel

def plan : Schedule 29761132003 29764415914 100788844339 100800488288 :=
  .leaf slice bounds.1

end Direct300.S8657
