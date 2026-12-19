import Direct300.Schedule

namespace Direct300.S2556

def slice : Slice := ⟨9292130075, 9295595320, 29747185074, 29758830083, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216578 := by decide +kernel

def plan : Schedule 9292130075 9295595320 29747185074 29758830083 :=
  .leaf slice bounds.1

end Direct300.S2556
