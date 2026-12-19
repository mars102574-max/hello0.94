import Direct300.Schedule

namespace Direct300.S6817

def slice : Slice := ⟨23688803240, 23692121134, 79363977432, 79375621382, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207369 := by decide +kernel

def plan : Schedule 23688803240 23692121134 79363977432 79375621382 :=
  .leaf slice bounds.1

end Direct300.S6817
