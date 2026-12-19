import Direct300.Schedule

namespace Direct300.S6661

def slice : Slice := ⟨23170951554, 23174272777, 77547521326, 77559165276, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207577 := by decide +kernel

def plan : Schedule 23170951554 23174272777 77547521326 77559165276 :=
  .leaf slice bounds.1

end Direct300.S6661
