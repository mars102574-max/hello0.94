import Direct300.Schedule

namespace Direct300.S4811

def slice : Slice := ⟨16985320622, 16988689332, 56006214925, 56017858874, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210545 := by decide +kernel

def plan : Schedule 16985320622 16988689332 56006214925 56017858874 :=
  .leaf slice bounds.1

end Direct300.S4811
