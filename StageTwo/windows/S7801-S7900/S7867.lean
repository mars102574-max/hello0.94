import Direct300.Schedule

namespace Direct300.S7867

def slice : Slice := ⟨27161584786, 27164882224, 91590124309, 91601768258, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206090 := by decide +kernel

def plan : Schedule 27161584786 27164882224 91590124309 91601768258 :=
  .leaf slice bounds.1

end Direct300.S7867
