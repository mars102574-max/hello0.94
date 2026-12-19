import Direct300.Schedule

namespace Direct300.S0419

def slice : Slice := ⟨1664126353, 1667894475, 4871905777, 4883537746, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 235508 := by decide +kernel

def plan : Schedule 1664126353 1667894475 4871905777 4883537746 :=
  .leaf slice bounds.1

end Direct300.S0419
