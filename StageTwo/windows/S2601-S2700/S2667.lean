import Direct300.Schedule

namespace Direct300.S2667

def slice : Slice := ⟨9676404402, 9679863010, 31039781121, 31051426130, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216163 := by decide +kernel

def plan : Schedule 9676404402 9679863010 31039781121 31051426130 :=
  .leaf slice bounds.1

end Direct300.S2667
