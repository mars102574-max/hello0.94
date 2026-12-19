import Direct300.Schedule

namespace Direct300.S0785

def slice : Slice := ⟨3020437574, 3024093438, 9129206659, 9140838628, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 228492 := by decide +kernel

def plan : Schedule 3020437574 3024093438 9129206659 9140838628 :=
  .leaf slice bounds.1

end Direct300.S0785
