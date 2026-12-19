import Direct300.Schedule

namespace Direct300.S8270

def slice : Slice := ⟨28489017225, 28492307587, 96282635921, 96294279868, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205648 := by decide +kernel

def plan : Schedule 28489017225 28492307587 96282635921 96294279868 :=
  .leaf slice bounds.1

end Direct300.S8270
