import Direct300.Schedule

namespace Direct300.S8168

def slice : Slice := ⟨28153310087, 28156602205, 95094953080, 95106597031, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205758 := by decide +kernel

def plan : Schedule 28153310087 28156602205 95094953080 95106597031 :=
  .leaf slice bounds.1

end Direct300.S8168
