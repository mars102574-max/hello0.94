import Direct300.Schedule

namespace Direct300.S6845

def slice : Slice := ⟨23781696316, 23785013621, 79690008016, 79701651965, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207332 := by decide +kernel

def plan : Schedule 23781696316 23785013621 79690008016 79701651965 :=
  .leaf slice bounds.1

end Direct300.S6845
