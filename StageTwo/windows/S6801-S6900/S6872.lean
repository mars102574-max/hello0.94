import Direct300.Schedule

namespace Direct300.S6872

def slice : Slice := ⟨23871256203, 23874572943, 80004394651, 80016038601, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207297 := by decide +kernel

def plan : Schedule 23871256203 23874572943 80004394651 80016038601 :=
  .leaf slice bounds.1

end Direct300.S6872
