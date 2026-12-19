import Direct300.Schedule

namespace Direct300.S7397

def slice : Slice := ⟨25609747460, 25613053664, 86117468090, 86129112040, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206638 := by decide +kernel

def plan : Schedule 25609747460 25613053664 86117468090 86129112040 :=
  .leaf slice bounds.1

end Direct300.S7397
