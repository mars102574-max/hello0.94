import Direct300.Schedule

namespace Direct300.S6452

def slice : Slice := ⟨22476336283, 22479662101, 75113935899, 75125579850, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207864 := by decide +kernel

def plan : Schedule 22476336283 22479662101 75113935899 75125579850 :=
  .leaf slice bounds.1

end Direct300.S6452
