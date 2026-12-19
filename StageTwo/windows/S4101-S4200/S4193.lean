import Direct300.Schedule

namespace Direct300.S4193

def slice : Slice := ⟨14897225679, 14900615166, 48810065508, 48821710519, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211843 := by decide +kernel

def plan : Schedule 14897225679 14900615166 48810065508 48821710519 :=
  .leaf slice bounds.1

end Direct300.S4193
