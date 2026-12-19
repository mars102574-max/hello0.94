import Direct300.Schedule

namespace Direct300.S5273

def slice : Slice := ⟨18538497188, 18541852381, 61385719553, 61397363501, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209700 := by decide +kernel

def plan : Schedule 18538497188 18541852381 61385719553 61397363501 :=
  .leaf slice bounds.1

end Direct300.S5273
