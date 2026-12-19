import Direct300.Schedule

namespace Direct300.S4059

def slice : Slice := ⟨14442707571, 14446101929, 47249634245, 47261279255, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212148 := by decide +kernel

def plan : Schedule 14442707571 14446101929 47249634245 47261279255 :=
  .leaf slice bounds.1

end Direct300.S4059
