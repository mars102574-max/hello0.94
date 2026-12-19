import Direct300.Schedule

namespace Direct300.S0052

def slice : Slice := ⟨228951198, 233169529, 598000938, 609696374, 11695436⟩

theorem bounds : slice.Valid ∧ slice.pages = 263646 := by decide +kernel

def plan : Schedule 228951198 233169529 598000938 609696374 :=
  .leaf slice bounds.1

end Direct300.S0052
