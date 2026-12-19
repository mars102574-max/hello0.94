import Direct300.Schedule

namespace Direct300.S8069

def slice : Slice := ⟨27827304353, 27830598197, 93942202088, 93953846040, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205866 := by decide +kernel

def plan : Schedule 27827304353 27830598197 93942202088 93953846040 :=
  .leaf slice bounds.1

end Direct300.S8069
