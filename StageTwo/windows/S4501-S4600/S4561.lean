import Direct300.Schedule

namespace Direct300.S4561

def slice : Slice := ⟨16142159359, 16145535984, 53095227573, 53106871522, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211040 := by decide +kernel

def plan : Schedule 16142159359 16145535984 53095227573 53106871522 :=
  .leaf slice bounds.1

end Direct300.S4561
