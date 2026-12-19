import Direct300.Schedule

namespace Direct300.S7056

def slice : Slice := ⟨24481187989, 24484500940, 82146881342, 82158525291, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207060 := by decide +kernel

def plan : Schedule 24481187989 24484500940 82146881342 82158525291 :=
  .leaf slice bounds.1

end Direct300.S7056
