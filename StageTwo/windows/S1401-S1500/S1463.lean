import Direct300.Schedule

namespace Direct300.S1463

def slice : Slice := ⟨5460603900, 5464158619, 17019189768, 17030834778, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222170 := by decide +kernel

def plan : Schedule 5460603900 5464158619 17019189768 17030834778 :=
  .leaf slice bounds.1

end Direct300.S1463
