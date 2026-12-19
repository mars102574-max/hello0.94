import Direct300.Schedule

namespace Direct300.S4616

def slice : Slice := ⟨16327825542, 16331200386, 53735644791, 53747288740, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210928 := by decide +kernel

def plan : Schedule 16327825542 16331200386 53735644791 53747288740 :=
  .leaf slice bounds.1

end Direct300.S4616
