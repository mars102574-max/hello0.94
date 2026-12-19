import Direct300.Schedule

namespace Direct300.S4472

def slice : Slice := ⟨15841508244, 15844887801, 52058916076, 52070560025, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211223 := by decide +kernel

def plan : Schedule 15841508244 15844887801 52058916076 52070560025 :=
  .leaf slice bounds.1

end Direct300.S4472
