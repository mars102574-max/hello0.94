import Direct300.Schedule

namespace Direct300.S0420

def slice : Slice := ⟨1667894475, 1671662159, 4883537746, 4895169718, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 235481 := by decide +kernel

def plan : Schedule 1667894475 1671662159 4883537746 4895169718 :=
  .leaf slice bounds.1

end Direct300.S0420
