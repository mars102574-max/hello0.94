import Direct300.Schedule

namespace Direct300.S4102

def slice : Slice := ⟨14588631682, 14592024458, 47750369649, 47762014659, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212049 := by decide +kernel

def plan : Schedule 14588631682 14592024458 47750369649 47762014659 :=
  .leaf slice bounds.1

end Direct300.S4102
