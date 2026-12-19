import Direct300.Schedule

namespace Direct300.S2670

def slice : Slice := ⟨9686780052, 9690238485, 31074716150, 31086361159, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216153 := by decide +kernel

def plan : Schedule 9686780052 9690238485 31074716150 31086361159 :=
  .leaf slice bounds.1

end Direct300.S2670
