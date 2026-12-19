import Direct300.Schedule

namespace Direct300.S2971

def slice : Slice := ⟨10725235462, 10728677331, 34579863987, 34591508998, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215117 := by decide +kernel

def plan : Schedule 10725235462 10728677331 34579863987 34591508998 :=
  .leaf slice bounds.1

end Direct300.S2971
