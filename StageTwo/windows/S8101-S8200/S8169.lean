import Direct300.Schedule

namespace Direct300.S8169

def slice : Slice := ⟨28156602205, 28159894305, 95106597031, 95118240980, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205757 := by decide +kernel

def plan : Schedule 28156602205 28159894305 95106597031 95118240980 :=
  .leaf slice bounds.1

end Direct300.S8169
