import Direct300.Schedule

namespace Direct300.S1889

def slice : Slice := ⟨6965677070, 6969190251, 21979963786, 21991608794, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219574 := by decide +kernel

def plan : Schedule 6965677070 6969190251 21979963786 21991608794 :=
  .leaf slice bounds.1

end Direct300.S1889
