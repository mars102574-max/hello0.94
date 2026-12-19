import Direct300.Schedule

namespace Direct300.S7977

def slice : Slice := ⟨27524195350, 27527490818, 92870958745, 92882602693, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205967 := by decide +kernel

def plan : Schedule 27524195350 27527490818 92870958745 92882602693 :=
  .leaf slice bounds.1

end Direct300.S7977
