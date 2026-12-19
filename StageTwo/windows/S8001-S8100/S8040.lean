import Direct300.Schedule

namespace Direct300.S8040

def slice : Slice := ⟨27731775246, 27735069600, 93604527554, 93616171505, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205898 := by decide +kernel

def plan : Schedule 27731775246 27735069600 93604527554 93616171505 :=
  .leaf slice bounds.1

end Direct300.S8040
