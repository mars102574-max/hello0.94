import Direct300.Schedule

namespace Direct300.S8025

def slice : Slice := ⟨27682357828, 27685652446, 93429868316, 93441512265, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205914 := by decide +kernel

def plan : Schedule 27682357828 27685652446 93429868316 93441512265 :=
  .leaf slice bounds.1

end Direct300.S8025
