import Direct300.Schedule

namespace Direct300.S5780

def slice : Slice := ⟨20236126630, 20239468397, 67289201899, 67300845850, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208861 := by decide +kernel

def plan : Schedule 20236126630 20239468397 67289201899 67300845850 :=
  .leaf slice bounds.1

end Direct300.S5780
