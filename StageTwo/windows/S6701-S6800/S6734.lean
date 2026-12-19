import Direct300.Schedule

namespace Direct300.S6734

def slice : Slice := ⟨23413344254, 23416663909, 78397529631, 78409173582, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207479 := by decide +kernel

def plan : Schedule 23413344254 23416663909 78397529631 78409173582 :=
  .leaf slice bounds.1

end Direct300.S6734
