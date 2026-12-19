import Direct300.Schedule

namespace Direct300.S0920

def slice : Slice := ⟨3512093015, 3515721522, 10699522558, 10711154526, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 226782 := by decide +kernel

def plan : Schedule 3512093015 3515721522 10699522558 10711154526 :=
  .leaf slice bounds.1

end Direct300.S0920
