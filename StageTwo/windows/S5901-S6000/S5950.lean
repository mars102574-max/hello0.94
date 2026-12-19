import Direct300.Schedule

namespace Direct300.S5950

def slice : Slice := ⟨20803868617, 20807206165, 69268673299, 69280317247, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208597 := by decide +kernel

def plan : Schedule 20803868617 20807206165 69268673299 69280317247 :=
  .leaf slice bounds.1

end Direct300.S5950
