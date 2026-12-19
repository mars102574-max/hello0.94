import Direct300.Schedule

namespace Direct300.S0614

def slice : Slice := ⟨2391738697, 2395437712, 7140139855, 7151771824, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 231189 := by decide +kernel

def plan : Schedule 2391738697 2395437712 7140139855 7151771824 :=
  .leaf slice bounds.1

end Direct300.S0614
