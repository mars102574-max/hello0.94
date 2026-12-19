import Direct300.Schedule

namespace Direct300.S5205

def slice : Slice := ⟨18310278411, 18313635512, 60593930990, 60605574942, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209819 := by decide +kernel

def plan : Schedule 18310278411 18313635512 60593930990 60605574942 :=
  .leaf slice bounds.1

end Direct300.S5205
