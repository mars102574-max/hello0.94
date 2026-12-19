import Direct300.Schedule

namespace Direct300.S8039

def slice : Slice := ⟨27728480875, 27731775246, 93592883606, 93604527554, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205899 := by decide +kernel

def plan : Schedule 27728480875 27731775246 93592883606 93604527554 :=
  .leaf slice bounds.1

end Direct300.S8039
