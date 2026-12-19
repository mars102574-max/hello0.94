import Direct300.Schedule

namespace Direct300.S1031

def slice : Slice := ⟨3913768396, 3917377510, 11990671185, 12002303156, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 225570 := by decide +kernel

def plan : Schedule 3913768396 3917377510 11990671185 12002303156 :=
  .leaf slice bounds.1

end Direct300.S1031
