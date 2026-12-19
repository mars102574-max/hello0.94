import Direct300.Schedule

namespace Direct300.S6687

def slice : Slice := ⟨23257296334, 23260616997, 77850264009, 77861907962, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 207542 := by decide +kernel

def plan : Schedule 23257296334 23260616997 77850264009 77861907962 :=
  .leaf slice bounds.1

end Direct300.S6687
