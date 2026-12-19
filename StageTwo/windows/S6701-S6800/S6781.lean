import Direct300.Schedule

namespace Direct300.S6781

def slice : Slice := ⟨23569344996, 23572663651, 78944795254, 78956439203, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207416 := by decide +kernel

def plan : Schedule 23569344996 23572663651 78944795254 78956439203 :=
  .leaf slice bounds.1

end Direct300.S6781
