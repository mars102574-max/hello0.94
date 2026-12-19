import Direct300.Schedule

namespace Direct300.S2671

def slice : Slice := ⟨9690238485, 9693696860, 31086361159, 31098006168, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216149 := by decide +kernel

def plan : Schedule 9690238485 9693696860 31086361159 31098006168 :=
  .leaf slice bounds.1

end Direct300.S2671
