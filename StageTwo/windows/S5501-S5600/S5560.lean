import Direct300.Schedule

namespace Direct300.S5560

def slice : Slice := ⟨19500316684, 19503664113, 64727533028, 64739176977, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209215 := by decide +kernel

def plan : Schedule 19500316684 19503664113 64727533028 64739176977 :=
  .leaf slice bounds.1

end Direct300.S5560
