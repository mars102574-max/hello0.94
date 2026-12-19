import Direct300.Schedule

namespace Direct300.S8116

def slice : Slice := ⟨27982096063, 27985389084, 94489467710, 94501111659, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205814 := by decide +kernel

def plan : Schedule 27982096063 27985389084 94489467710 94501111659 :=
  .leaf slice bounds.1

end Direct300.S8116
