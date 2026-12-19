import Direct300.Schedule

namespace Direct300.S8268

def slice : Slice := ⟨28482436449, 28485726845, 96259348021, 96270991968, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205650 := by decide +kernel

def plan : Schedule 28482436449 28485726845 96259348021 96270991968 :=
  .leaf slice bounds.1

end Direct300.S8268
