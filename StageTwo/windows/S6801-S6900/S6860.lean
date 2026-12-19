import Direct300.Schedule

namespace Direct300.S6860

def slice : Slice := ⟨23831453693, 23834770684, 79864667258, 79876311207, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207312 := by decide +kernel

def plan : Schedule 23831453693 23834770684 79864667258 79876311207 :=
  .leaf slice bounds.1

end Direct300.S6860
