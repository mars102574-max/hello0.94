import Direct300.Schedule

namespace Direct300.S2451

def slice : Slice := ⟨8927933639, 8931405456, 28524459085, 28536104092, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 216989 := by decide +kernel

def plan : Schedule 8927933639 8931405456 28524459085 28536104092 :=
  .leaf slice bounds.1

end Direct300.S2451
