import Direct300.Schedule

namespace Direct300.S4637

def slice : Slice := ⟨16398690519, 16402064689, 53980167727, 53991811677, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210886 := by decide +kernel

def plan : Schedule 16398690519 16402064689 53980167727 53991811677 :=
  .leaf slice bounds.1

end Direct300.S4637
