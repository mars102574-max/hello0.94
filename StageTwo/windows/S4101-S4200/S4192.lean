import Direct300.Schedule

namespace Direct300.S4192

def slice : Slice := ⟨14893836157, 14897225679, 48798420500, 48810065508, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211846 := by decide +kernel

def plan : Schedule 14893836157 14897225679 48798420500 48810065508 :=
  .leaf slice bounds.1

end Direct300.S4192
