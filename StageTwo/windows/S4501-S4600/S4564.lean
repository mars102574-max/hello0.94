import Direct300.Schedule

namespace Direct300.S4564

def slice : Slice := ⟨16152289137, 16155665664, 53130159422, 53141803371, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211033 := by decide +kernel

def plan : Schedule 16152289137 16155665664 53130159422 53141803371 :=
  .leaf slice bounds.1

end Direct300.S4564
