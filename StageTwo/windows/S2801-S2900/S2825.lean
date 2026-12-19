import Direct300.Schedule

namespace Direct300.S2825

def slice : Slice := ⟨10222154951, 10225604615, 32879692609, 32891337621, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 215604 := by decide +kernel

def plan : Schedule 10222154951 10225604615 32879692609 32891337621 :=
  .leaf slice bounds.1

end Direct300.S2825
