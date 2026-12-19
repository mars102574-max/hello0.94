import Direct300.Schedule

namespace Direct300.S0117

def slice : Slice := ⟨494394953, 498419679, 1351891366, 1363539877, 11648511⟩

theorem bounds : slice.Valid ∧ slice.pages = 251546 := by decide +kernel

def plan : Schedule 494394953 498419679 1351891366 1363539877 :=
  .leaf slice bounds.1

end Direct300.S0117
