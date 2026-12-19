import Direct300.Schedule

namespace Direct300.S2553

def slice : Slice := ⟨9281733974, 9285199402, 29712250047, 29723895055, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216590 := by decide +kernel

def plan : Schedule 9281733974 9285199402 29712250047 29723895055 :=
  .leaf slice bounds.1

end Direct300.S2553
