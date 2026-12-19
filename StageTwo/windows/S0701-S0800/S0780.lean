import Direct300.Schedule

namespace Direct300.S0780

def slice : Slice := ⟨3002154928, 3005811902, 9071046810, 9082678781, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 228561 := by decide +kernel

def plan : Schedule 3002154928 3005811902 9071046810 9082678781 :=
  .leaf slice bounds.1

end Direct300.S0780
