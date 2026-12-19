import Direct300.Schedule

namespace Direct300.S7367

def slice : Slice := ⟨25510552357, 25513859141, 85768149605, 85779793555, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206674 := by decide +kernel

def plan : Schedule 25510552357 25513859141 85768149605 85779793555 :=
  .leaf slice bounds.1

end Direct300.S7367
