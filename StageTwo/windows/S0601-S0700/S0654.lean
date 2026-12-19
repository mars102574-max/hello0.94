import Direct300.Schedule

namespace Direct300.S0654

def slice : Slice := ⟨2539478762, 2543166599, 7605418638, 7617050608, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 230490 := by decide +kernel

def plan : Schedule 2539478762 2543166599 7605418638 7617050608 :=
  .leaf slice bounds.1

end Direct300.S0654
