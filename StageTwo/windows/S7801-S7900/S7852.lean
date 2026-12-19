import Direct300.Schedule

namespace Direct300.S7852

def slice : Slice := ⟨27112121049, 27115418758, 91415465067, 91427109016, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206107 := by decide +kernel

def plan : Schedule 27112121049 27115418758 91415465067 91427109016 :=
  .leaf slice bounds.1

end Direct300.S7852
