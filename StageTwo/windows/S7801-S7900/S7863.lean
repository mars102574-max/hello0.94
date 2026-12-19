import Direct300.Schedule

namespace Direct300.S7863

def slice : Slice := ⟨27148394854, 27151692364, 91543548513, 91555192462, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206095 := by decide +kernel

def plan : Schedule 27148394854 27151692364 91543548513 91555192462 :=
  .leaf slice bounds.1

end Direct300.S7863
