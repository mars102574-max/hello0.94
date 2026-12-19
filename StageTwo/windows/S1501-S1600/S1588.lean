import Direct300.Schedule

namespace Direct300.S1588

def slice : Slice := ⟨5904098580, 5907639869, 18474815946, 18486460957, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 221331 := by decide +kernel

def plan : Schedule 5904098580 5907639869 18474815946 18486460957 :=
  .leaf slice bounds.1

end Direct300.S1588
