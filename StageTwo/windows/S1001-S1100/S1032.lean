import Direct300.Schedule

namespace Direct300.S1032

def slice : Slice := ⟨3917377510, 3920986459, 12002303156, 12013935123, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 225560 := by decide +kernel

def plan : Schedule 3917377510 3920986459 12002303156 12013935123 :=
  .leaf slice bounds.1

end Direct300.S1032
