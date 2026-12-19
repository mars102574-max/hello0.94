import Direct300.Schedule

namespace Direct300.S6914

def slice : Slice := ⟨24010541333, 24013857198, 80493440526, 80505084474, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207242 := by decide +kernel

def plan : Schedule 24010541333 24013857198 80493440526 80505084474 :=
  .leaf slice bounds.1

end Direct300.S6914
