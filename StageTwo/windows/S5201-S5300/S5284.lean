import Direct300.Schedule

namespace Direct300.S5284

def slice : Slice := ⟨18575402783, 18578757670, 61513802995, 61525446943, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209681 := by decide +kernel

def plan : Schedule 18575402783 18578757670 61513802995 61525446943 :=
  .leaf slice bounds.1

end Direct300.S5284
