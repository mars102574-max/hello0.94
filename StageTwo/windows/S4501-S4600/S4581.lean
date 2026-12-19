import Direct300.Schedule

namespace Direct300.S4581

def slice : Slice := ⟨16209685677, 16213061652, 53328106561, 53339750511, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210999 := by decide +kernel

def plan : Schedule 16209685677 16213061652 53328106561 53339750511 :=
  .leaf slice bounds.1

end Direct300.S4581
