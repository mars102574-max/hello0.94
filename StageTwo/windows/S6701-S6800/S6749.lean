import Direct300.Schedule

namespace Direct300.S6749

def slice : Slice := ⟨23463136834, 23466456169, 78572188874, 78583832824, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207459 := by decide +kernel

def plan : Schedule 23463136834 23466456169 78572188874 78583832824 :=
  .leaf slice bounds.1

end Direct300.S6749
