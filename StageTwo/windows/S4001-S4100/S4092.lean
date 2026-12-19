import Direct300.Schedule

namespace Direct300.S4092

def slice : Slice := ⟨14554701908, 14558095050, 47633919556, 47645564565, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212072 := by decide +kernel

def plan : Schedule 14554701908 14558095050 47633919556 47645564565 :=
  .leaf slice bounds.1

end Direct300.S4092
