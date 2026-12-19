import Direct300.Schedule

namespace Direct300.S7197

def slice : Slice := ⟨24948115128, 24951425247, 83788678208, 83800322158, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206883 := by decide +kernel

def plan : Schedule 24948115128 24951425247 83788678208 83800322158 :=
  .leaf slice bounds.1

end Direct300.S7197
