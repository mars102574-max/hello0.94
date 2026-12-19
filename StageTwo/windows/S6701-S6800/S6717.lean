import Direct300.Schedule

namespace Direct300.S6717

def slice : Slice := ⟨23356906855, 23360226873, 78199582495, 78211226443, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207502 := by decide +kernel

def plan : Schedule 23356906855 23360226873 78199582495 78211226443 :=
  .leaf slice bounds.1

end Direct300.S6717
