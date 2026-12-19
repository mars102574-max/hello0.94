import Direct300.Schedule

namespace Direct300.S5521

def slice : Slice := ⟨19369746394, 19373094852, 64273419003, 64285062952, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209279 := by decide +kernel

def plan : Schedule 19369746394 19373094852 64273419003 64285062952 :=
  .leaf slice bounds.1

end Direct300.S5521
