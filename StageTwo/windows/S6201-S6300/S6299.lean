import Direct300.Schedule

namespace Direct300.S6299

def slice : Slice := ⟨21967220337, 21970549622, 73332411639, 73344055589, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208081 := by decide +kernel

def plan : Schedule 21967220337 21970549622 73332411639 73344055589 :=
  .leaf slice bounds.1

end Direct300.S6299
