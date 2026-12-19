import Direct300.Schedule

namespace Direct300.S2301

def slice : Slice := ⟨8406418929, 8409900688, 26777707671, 26789352679, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217610 := by decide +kernel

def plan : Schedule 8406418929 8409900688 26777707671 26789352679 :=
  .leaf slice bounds.1

end Direct300.S2301
