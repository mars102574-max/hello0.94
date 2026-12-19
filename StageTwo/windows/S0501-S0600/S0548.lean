import Direct300.Schedule

namespace Direct300.S0548

def slice : Slice := ⟨2146937220, 2150656544, 6372429858, 6384061828, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 232458 := by decide +kernel

def plan : Schedule 2146937220 2150656544 6372429858 6384061828 :=
  .leaf slice bounds.1

end Direct300.S0548
