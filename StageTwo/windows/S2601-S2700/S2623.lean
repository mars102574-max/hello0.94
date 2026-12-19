import Direct300.Schedule

namespace Direct300.S2623

def slice : Slice := ⟨9524167440, 9527628642, 30527400707, 30539045715, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216326 := by decide +kernel

def plan : Schedule 9524167440 9527628642 30527400707 30539045715 :=
  .leaf slice bounds.1

end Direct300.S2623
