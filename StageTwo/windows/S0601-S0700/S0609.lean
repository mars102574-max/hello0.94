import Direct300.Schedule

namespace Direct300.S0609

def slice : Slice := ⟨2373239266, 2376939734, 7081980008, 7093611975, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 231280 := by decide +kernel

def plan : Schedule 2373239266 2376939734 7081980008 7093611975 :=
  .leaf slice bounds.1

end Direct300.S0609
