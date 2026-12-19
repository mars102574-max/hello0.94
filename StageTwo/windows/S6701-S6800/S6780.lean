import Direct300.Schedule

namespace Direct300.S6780

def slice : Slice := ⟨23566026320, 23569344996, 78933151303, 78944795254, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207418 := by decide +kernel

def plan : Schedule 23566026320 23569344996 78933151303 78944795254 :=
  .leaf slice bounds.1

end Direct300.S6780
