import Direct300.Schedule

namespace Direct300.S6599

def slice : Slice := ⟨22964993391, 22968315961, 76825596463, 76837240414, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207661 := by decide +kernel

def plan : Schedule 22964993391 22968315961 76825596463 76837240414 :=
  .leaf slice bounds.1

end Direct300.S6599
