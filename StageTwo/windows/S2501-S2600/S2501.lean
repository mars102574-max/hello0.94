import Direct300.Schedule

namespace Direct300.S2501

def slice : Slice := ⟨9101446630, 9104915280, 29106709556, 29118354564, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216791 := by decide +kernel

def plan : Schedule 9101446630 9104915280 29106709556 29118354564 :=
  .leaf slice bounds.1

end Direct300.S2501
