import Direct300.Schedule

namespace Direct300.S6518

def slice : Slice := ⟨22695792447, 22699116796, 75882436563, 75894080510, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207772 := by decide +kernel

def plan : Schedule 22695792447 22699116796 75882436563 75894080510 :=
  .leaf slice bounds.1

end Direct300.S6518
