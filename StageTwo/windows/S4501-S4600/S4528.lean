import Direct300.Schedule

namespace Direct300.S4528

def slice : Slice := ⟨16030712397, 16034090102, 52710977244, 52722621193, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211107 := by decide +kernel

def plan : Schedule 16030712397 16034090102 52710977244 52722621193 :=
  .leaf slice bounds.1

end Direct300.S4528
