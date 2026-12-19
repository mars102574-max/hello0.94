import Direct300.Schedule

namespace Direct300.S4524

def slice : Slice := ⟨16017201248, 16020579085, 52664401445, 52676045397, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 211115 := by decide +kernel

def plan : Schedule 16017201248 16020579085 52664401445 52676045397 :=
  .leaf slice bounds.1

end Direct300.S4524
