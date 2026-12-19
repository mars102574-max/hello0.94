import Direct300.Schedule

namespace Direct300.S8458

def slice : Slice := ⟨29107307363, 29110594551, 98471698408, 98483342356, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205450 := by decide +kernel

def plan : Schedule 29107307363 29110594551 98471698408 98483342356 :=
  .leaf slice bounds.1

end Direct300.S8458
