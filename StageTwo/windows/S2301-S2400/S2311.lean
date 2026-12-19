import Direct300.Schedule

namespace Direct300.S2311

def slice : Slice := ⟨8441233440, 8444714515, 26894157762, 26905802773, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217568 := by decide +kernel

def plan : Schedule 8441233440 8444714515 26894157762 26905802773 :=
  .leaf slice bounds.1

end Direct300.S2311
