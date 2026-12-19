import Direct300.Schedule

namespace Direct300.S5850

def slice : Slice := ⟨20469989665, 20473329678, 68104278359, 68115922306, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208751 := by decide +kernel

def plan : Schedule 20469989665 20473329678 68104278359 68115922306 :=
  .leaf slice bounds.1

end Direct300.S5850
