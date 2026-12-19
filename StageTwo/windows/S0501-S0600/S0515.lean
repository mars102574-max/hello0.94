import Direct300.Schedule

namespace Direct300.S0515

def slice : Slice := ⟨2024011505, 2027742012, 5988574862, 6000206832, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 233157 := by decide +kernel

def plan : Schedule 2024011505 2027742012 5988574862 6000206832 :=
  .leaf slice bounds.1

end Direct300.S0515
