import Direct300.Schedule

namespace Direct300.S8597

def slice : Slice := ⟨29564067513, 29567352403, 100090207377, 100101851325, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205306 := by decide +kernel

def plan : Schedule 29564067513 29567352403 100090207377 100101851325 :=
  .leaf slice bounds.1

end Direct300.S8597
