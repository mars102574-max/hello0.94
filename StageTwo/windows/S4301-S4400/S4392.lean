import Direct300.Schedule

namespace Direct300.S4392

def slice : Slice := ⟨15571035058, 15574417305, 51127400125, 51139044073, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211391 := by decide +kernel

def plan : Schedule 15571035058 15574417305 51127400125 51139044073 :=
  .leaf slice bounds.1

end Direct300.S4392
