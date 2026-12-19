import Direct300.Schedule

namespace Direct300.S5807

def slice : Slice := ⟨20326345488, 20329686576, 67603588532, 67615232484, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208818 := by decide +kernel

def plan : Schedule 20326345488 20329686576 67603588532 67615232484 :=
  .leaf slice bounds.1

end Direct300.S5807
