import Direct300.Schedule

namespace Direct300.S4479

def slice : Slice := ⟨15865164446, 15868543770, 52140423722, 52152067671, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211208 := by decide +kernel

def plan : Schedule 15865164446 15868543770 52140423722 52152067671 :=
  .leaf slice bounds.1

end Direct300.S4479
