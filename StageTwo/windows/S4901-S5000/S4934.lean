import Direct300.Schedule

namespace Direct300.S4934

def slice : Slice := ⟨17399443231, 17402808209, 57438420701, 57450064651, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210312 := by decide +kernel

def plan : Schedule 17399443231 17402808209 57438420701 57450064651 :=
  .leaf slice bounds.1

end Direct300.S4934
