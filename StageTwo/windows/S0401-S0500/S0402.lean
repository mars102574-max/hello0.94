import Direct300.Schedule

namespace Direct300.S0402

def slice : Slice := ⟨1600000000, 1603775763, 4674162293, 4685794265, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 235986 := by decide +kernel

def plan : Schedule 1600000000 1603775763 4674162293 4685794265 :=
  .leaf slice bounds.1

end Direct300.S0402
