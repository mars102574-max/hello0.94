import Direct300.Schedule

namespace Direct300.S5982

def slice : Slice := ⟨20910658077, 20913994846, 69641279679, 69652923628, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208549 := by decide +kernel

def plan : Schedule 20910658077 20913994846 69641279679 69652923628 :=
  .leaf slice bounds.1

end Direct300.S5982
