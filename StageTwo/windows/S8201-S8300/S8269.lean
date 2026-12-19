import Direct300.Schedule

namespace Direct300.S8269

def slice : Slice := ⟨28485726845, 28489017225, 96270991968, 96282635921, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 205649 := by decide +kernel

def plan : Schedule 28485726845 28489017225 96270991968 96282635921 :=
  .leaf slice bounds.1

end Direct300.S8269
