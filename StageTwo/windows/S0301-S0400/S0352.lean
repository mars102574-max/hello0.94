import Direct300.Schedule

namespace Direct300.S0352

def slice : Slice := ⟨1410134563, 1413944339, 4091148982, 4102809247, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 238111 := by decide +kernel

def plan : Schedule 1410134563 1413944339 4091148982 4102809247 :=
  .leaf slice bounds.1

end Direct300.S0352
