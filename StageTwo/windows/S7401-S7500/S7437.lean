import Direct300.Schedule

namespace Direct300.S7437

def slice : Slice := ⟨25741980604, 25745286039, 86583226063, 86594870013, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206590 := by decide +kernel

def plan : Schedule 25741980604 25745286039 86583226063 86594870013 :=
  .leaf slice bounds.1

end Direct300.S7437
