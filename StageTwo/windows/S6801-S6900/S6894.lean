import Direct300.Schedule

namespace Direct300.S6894

def slice : Slice := ⟨23944219661, 23947535942, 80260561536, 80272205485, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207268 := by decide +kernel

def plan : Schedule 23944219661 23947535942 80260561536 80272205485 :=
  .leaf slice bounds.1

end Direct300.S6894
