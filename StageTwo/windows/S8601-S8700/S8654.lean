import Direct300.Schedule

namespace Direct300.S8654

def slice : Slice := ⟨29751280173, 29754564133, 100753912491, 100765556442, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205248 := by decide +kernel

def plan : Schedule 29751280173 29754564133 100753912491 100765556442 :=
  .leaf slice bounds.1

end Direct300.S8654
