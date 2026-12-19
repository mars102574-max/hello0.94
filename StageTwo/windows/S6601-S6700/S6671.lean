import Direct300.Schedule

namespace Direct300.S6671

def slice : Slice := ⟨23204162810, 23207483817, 77663960819, 77675604769, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207563 := by decide +kernel

def plan : Schedule 23204162810 23207483817 77663960819 77675604769 :=
  .leaf slice bounds.1

end Direct300.S6671
