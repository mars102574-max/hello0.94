import Direct300.Schedule

namespace Direct300.S4393

def slice : Slice := ⟨15574417305, 15577799519, 51139044073, 51150688023, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211389 := by decide +kernel

def plan : Schedule 15574417305 15577799519 51139044073 51150688023 :=
  .leaf slice bounds.1

end Direct300.S4393
