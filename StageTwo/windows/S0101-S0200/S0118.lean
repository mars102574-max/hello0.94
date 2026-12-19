import Direct300.Schedule

namespace Direct300.S0118

def slice : Slice := ⟨498419679, 502442620, 1363539877, 1375188391, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 251434 := by decide +kernel

def plan : Schedule 498419679 502442620 1363539877 1375188391 :=
  .leaf slice bounds.1

end Direct300.S0118
