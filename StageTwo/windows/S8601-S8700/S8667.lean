import Direct300.Schedule

namespace Direct300.S8667

def slice : Slice := ⟨29793970381, 29797254129, 100905283835, 100916927784, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205235 := by decide +kernel

def plan : Schedule 29793970381 29797254129 100905283835 100916927784 :=
  .leaf slice bounds.1

end Direct300.S8667
