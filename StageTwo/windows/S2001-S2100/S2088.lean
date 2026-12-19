import Direct300.Schedule

namespace Direct300.S2088

def slice : Slice := ⟨7663185147, 7666682308, 24297320661, 24308965671, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218573 := by decide +kernel

def plan : Schedule 7663185147 7666682308 24297320661 24308965671 :=
  .leaf slice bounds.1

end Direct300.S2088
