import Direct300.Schedule

namespace Direct300.S2791

def slice : Slice := ⟨10104833606, 10108285147, 32483762290, 32495407298, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215722 := by decide +kernel

def plan : Schedule 10104833606 10108285147 32483762290 32495407298 :=
  .leaf slice bounds.1

end Direct300.S2791
