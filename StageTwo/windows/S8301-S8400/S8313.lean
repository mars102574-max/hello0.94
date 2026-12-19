import Direct300.Schedule

namespace Direct300.S8313

def slice : Slice := ⟨28630487401, 28633777031, 96783325744, 96794969695, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205602 := by decide +kernel

def plan : Schedule 28630487401 28633777031 96783325744 96794969695 :=
  .leaf slice bounds.1

end Direct300.S8313
