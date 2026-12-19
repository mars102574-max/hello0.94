import Direct300.Schedule

namespace Direct300.S0406

def slice : Slice := ⟨1615100301, 1618874235, 4720690172, 4732322143, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 235871 := by decide +kernel

def plan : Schedule 1615100301 1618874235 4720690172 4732322143 :=
  .leaf slice bounds.1

end Direct300.S0406
