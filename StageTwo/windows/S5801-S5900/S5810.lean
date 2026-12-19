import Direct300.Schedule

namespace Direct300.S5810

def slice : Slice := ⟨20336368675, 20339709688, 67638520380, 67650164332, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208814 := by decide +kernel

def plan : Schedule 20336368675 20339709688 67638520380 67650164332 :=
  .leaf slice bounds.1

end Direct300.S5810
