import Direct300.Schedule

namespace Direct300.S6859

def slice : Slice := ⟨23828136681, 23831453693, 79853023307, 79864667258, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207314 := by decide +kernel

def plan : Schedule 23828136681 23831453693 79853023307 79864667258 :=
  .leaf slice bounds.1

end Direct300.S6859
