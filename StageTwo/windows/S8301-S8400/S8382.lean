import Direct300.Schedule

namespace Direct300.S8382

def slice : Slice := ⟨28857432087, 28860720549, 97586758254, 97598402203, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205529 := by decide +kernel

def plan : Schedule 28857432087 28860720549 97586758254 97598402203 :=
  .leaf slice bounds.1

end Direct300.S8382
