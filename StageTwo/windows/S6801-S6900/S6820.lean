import Direct300.Schedule

namespace Direct300.S6820

def slice : Slice := ⟨23698756859, 23702074690, 79398909281, 79410553232, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207365 := by decide +kernel

def plan : Schedule 23698756859 23702074690 79398909281 79410553232 :=
  .leaf slice bounds.1

end Direct300.S6820
