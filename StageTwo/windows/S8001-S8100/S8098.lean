import Direct300.Schedule

namespace Direct300.S8098

def slice : Slice := ⟨27922818698, 27926112033, 94279876623, 94291520570, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205834 := by decide +kernel

def plan : Schedule 27922818698 27926112033 94279876623 94291520570 :=
  .leaf slice bounds.1

end Direct300.S8098
