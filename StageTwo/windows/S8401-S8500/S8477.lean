import Direct300.Schedule

namespace Direct300.S8477

def slice : Slice := ⟨29169761091, 29173047963, 98692933446, 98704577395, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205430 := by decide +kernel

def plan : Schedule 29169761091 29173047963 98692933446 98704577395 :=
  .leaf slice bounds.1

end Direct300.S8477
