import Direct300.Schedule

namespace Direct300.S7849

def slice : Slice := ⟨27102227814, 27105525577, 91380533219, 91392177168, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206111 := by decide +kernel

def plan : Schedule 27102227814 27105525577 91380533219 91392177168 :=
  .leaf slice bounds.1

end Direct300.S7849
