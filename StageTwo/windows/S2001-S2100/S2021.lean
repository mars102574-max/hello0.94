import Direct300.Schedule

namespace Direct300.S2021

def slice : Slice := ⟨7428699577, 7432201939, 23517105029, 23528750040, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218898 := by decide +kernel

def plan : Schedule 7428699577 7432201939 23517105029 23528750040 :=
  .leaf slice bounds.1

end Direct300.S2021
