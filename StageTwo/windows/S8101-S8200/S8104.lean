import Direct300.Schedule

namespace Direct300.S8104

def slice : Slice := ⟨27942578448, 27945871679, 94349740317, 94361384268, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205827 := by decide +kernel

def plan : Schedule 27942578448 27945871679 94349740317 94361384268 :=
  .leaf slice bounds.1

end Direct300.S8104
