import Direct300.Schedule

namespace Direct300.S0393

def slice : Slice := ⟨1565914502, 1569703659, 4569219898, 4580880164, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 236823 := by decide +kernel

def plan : Schedule 1565914502 1569703659 4569219898 4580880164 :=
  .leaf slice bounds.1

end Direct300.S0393
