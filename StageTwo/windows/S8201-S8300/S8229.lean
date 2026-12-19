import Direct300.Schedule

namespace Direct300.S8229

def slice : Slice := ⟨28354097628, 28357388693, 95805233995, 95816877944, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205692 := by decide +kernel

def plan : Schedule 28354097628 28357388693 95805233995 95816877944 :=
  .leaf slice bounds.1

end Direct300.S8229
