import Direct300.Schedule

namespace Direct300.S9122

def slice : Slice := ⟨31286429117, 31289705678, 106203280813, 106214924765, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204786 := by decide +kernel

def plan : Schedule 31286429117 31289705678 106203280813 106214924765 :=
  .leaf slice bounds.1

end Direct300.S9122
