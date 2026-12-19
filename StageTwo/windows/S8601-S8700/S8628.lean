import Direct300.Schedule

namespace Direct300.S8628

def slice : Slice := ⟨29665891504, 29669175888, 100451169806, 100462813758, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205274 := by decide +kernel

def plan : Schedule 29665891504 29669175888 100451169806 100462813758 :=
  .leaf slice bounds.1

end Direct300.S8628
