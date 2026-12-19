import Direct300.Schedule

namespace Direct300.S2420

def slice : Slice := ⟨8820275374, 8823749191, 28163463793, 28175108802, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217114 := by decide +kernel

def plan : Schedule 8820275374 8823749191 28163463793 28175108802 :=
  .leaf slice bounds.1

end Direct300.S2420
