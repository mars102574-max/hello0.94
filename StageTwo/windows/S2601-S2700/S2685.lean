import Direct300.Schedule

namespace Direct300.S2685

def slice : Slice := ⟨9738650435, 9742107996, 31249391291, 31261036301, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216098 := by decide +kernel

def plan : Schedule 9738650435 9742107996 31249391291 31261036301 :=
  .leaf slice bounds.1

end Direct300.S2685
