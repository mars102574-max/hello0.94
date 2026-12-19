import Direct300.Schedule

namespace Direct300.S7987

def slice : Slice := ⟨27557149234, 27560444525, 92987398238, 92999042187, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205956 := by decide +kernel

def plan : Schedule 27557149234 27560444525 92987398238 92999042187 :=
  .leaf slice bounds.1

end Direct300.S7987
