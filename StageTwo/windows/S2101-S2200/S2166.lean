import Direct300.Schedule

namespace Direct300.S2166

def slice : Slice := ⟨7935737689, 7939229019, 25205631397, 25217276407, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218209 := by decide +kernel

def plan : Schedule 7935737689 7939229019 25205631397 25217276407 :=
  .leaf slice bounds.1

end Direct300.S2166
