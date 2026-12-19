import Direct300.Schedule

namespace Direct300.S1587

def slice : Slice := ⟨5900557189, 5904098580, 18463170937, 18474815946, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221337 := by decide +kernel

def plan : Schedule 5900557189 5904098580 18463170937 18474815946 :=
  .leaf slice bounds.1

end Direct300.S1587
