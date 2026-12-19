import Direct300.Schedule

namespace Direct300.S7697

def slice : Slice := ⟨26600756016, 26604056558, 89610652910, 89622296861, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206284 := by decide +kernel

def plan : Schedule 26600756016 26604056558 89610652910 89622296861 :=
  .leaf slice bounds.1

end Direct300.S7697
