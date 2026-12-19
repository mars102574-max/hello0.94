import Direct300.Schedule

namespace Direct300.S6008

def slice : Slice := ⟨20997406196, 21000742335, 69944022365, 69955666314, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208509 := by decide +kernel

def plan : Schedule 20997406196 21000742335 69944022365 69955666314 :=
  .leaf slice bounds.1

end Direct300.S6008
