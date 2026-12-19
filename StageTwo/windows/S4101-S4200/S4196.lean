import Direct300.Schedule

namespace Direct300.S4196

def slice : Slice := ⟨14907394031, 14910783411, 48845000535, 48856645547, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211837 := by decide +kernel

def plan : Schedule 14907394031 14910783411 48845000535 48856645547 :=
  .leaf slice bounds.1

end Direct300.S4196
