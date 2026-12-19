import Direct300.Schedule

namespace Direct300.S6364

def slice : Slice := ⟨22183576285, 22186904086, 74089268352, 74100912301, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207988 := by decide +kernel

def plan : Schedule 22183576285 22186904086 74089268352 74100912301 :=
  .leaf slice bounds.1

end Direct300.S6364
