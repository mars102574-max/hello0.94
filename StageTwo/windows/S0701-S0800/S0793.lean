import Direct300.Schedule

namespace Direct300.S0793

def slice : Slice := ⟨3049678313, 3053332417, 9222262417, 9233894386, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 228382 := by decide +kernel

def plan : Schedule 3049678313 3053332417 9222262417 9233894386 :=
  .leaf slice bounds.1

end Direct300.S0793
