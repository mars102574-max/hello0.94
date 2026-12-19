import Direct300.Schedule

namespace Direct300.S9051

def slice : Slice := ⟨31053753934, 31057031590, 105376560407, 105388204356, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204854 := by decide +kernel

def plan : Schedule 31053753934 31057031590 105376560407 105388204356 :=
  .leaf slice bounds.1

end Direct300.S9051
