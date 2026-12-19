import Direct300.Schedule

namespace Direct300.S8103

def slice : Slice := ⟨27939285200, 27942578448, 94338096368, 94349740317, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205828 := by decide +kernel

def plan : Schedule 27939285200 27942578448 94338096368 94349740317 :=
  .leaf slice bounds.1

end Direct300.S8103
