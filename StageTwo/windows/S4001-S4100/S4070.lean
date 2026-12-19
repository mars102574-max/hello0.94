import Direct300.Schedule

namespace Direct300.S4070

def slice : Slice := ⟨14480043477, 14483437429, 47377729348, 47389374359, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212122 := by decide +kernel

def plan : Schedule 14480043477 14483437429 47377729348 47389374359 :=
  .leaf slice bounds.1

end Direct300.S4070
