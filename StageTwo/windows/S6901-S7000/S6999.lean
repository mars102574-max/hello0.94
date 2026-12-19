import Direct300.Schedule

namespace Direct300.S6999

def slice : Slice := ⟨24292316133, 24295630246, 81483176226, 81494820175, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207133 := by decide +kernel

def plan : Schedule 24292316133 24295630246 81483176226 81494820175 :=
  .leaf slice bounds.1

end Direct300.S6999
