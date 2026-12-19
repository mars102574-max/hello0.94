import Direct300.Schedule

namespace Direct300.S5774

def slice : Slice := ⟨20216075503, 20219417421, 67219338204, 67230982154, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208870 := by decide +kernel

def plan : Schedule 20216075503 20219417421 67219338204 67230982154 :=
  .leaf slice bounds.1

end Direct300.S5774
