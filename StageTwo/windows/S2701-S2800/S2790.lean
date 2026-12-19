import Direct300.Schedule

namespace Direct300.S2790

def slice : Slice := ⟨10101382009, 10104833606, 32472117279, 32483762290, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215725 := by decide +kernel

def plan : Schedule 10101382009 10104833606 32472117279 32483762290 :=
  .leaf slice bounds.1

end Direct300.S2790
