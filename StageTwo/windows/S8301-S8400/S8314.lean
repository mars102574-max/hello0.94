import Direct300.Schedule

namespace Direct300.S8314

def slice : Slice := ⟨28633777031, 28637066643, 96794969695, 96806613643, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205601 := by decide +kernel

def plan : Schedule 28633777031 28637066643 96794969695 96806613643 :=
  .leaf slice bounds.1

end Direct300.S8314
