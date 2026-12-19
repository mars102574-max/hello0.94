import Direct300.Schedule

namespace Direct300.S0353

def slice : Slice := ⟨1413944339, 1417753582, 4102809247, 4114469513, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 238078 := by decide +kernel

def plan : Schedule 1413944339 1417753582 4102809247 4114469513 :=
  .leaf slice bounds.1

end Direct300.S0353
