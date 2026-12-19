import Direct300.Schedule

namespace Direct300.S2830

def slice : Slice := ⟨10239402719, 10242852108, 32937917658, 32949562667, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215587 := by decide +kernel

def plan : Schedule 10239402719 10242852108 32937917658 32949562667 :=
  .leaf slice bounds.1

end Direct300.S2830
