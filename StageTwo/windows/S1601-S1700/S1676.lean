import Direct300.Schedule

namespace Direct300.S1676

def slice : Slice := ⟨6215346223, 6218878731, 19499576776, 19511221787, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220782 := by decide +kernel

def plan : Schedule 6215346223 6218878731 19499576776 19511221787 :=
  .leaf slice bounds.1

end Direct300.S1676
