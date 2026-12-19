import Direct300.Schedule

namespace Direct300.S6453

def slice : Slice := ⟨22479662101, 22482987896, 75125579850, 75137223798, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207863 := by decide +kernel

def plan : Schedule 22479662101 22482987896 75125579850 75137223798 :=
  .leaf slice bounds.1

end Direct300.S6453
