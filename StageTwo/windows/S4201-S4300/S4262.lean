import Direct300.Schedule

namespace Direct300.S4262

def slice : Slice := ⟨15131016937, 15134403981, 49613571158, 49625216169, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211691 := by decide +kernel

def plan : Schedule 15131016937 15134403981 49613571158 49625216169 :=
  .leaf slice bounds.1

end Direct300.S4262
