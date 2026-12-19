import Direct300.Schedule

namespace Direct300.S7592

def slice : Slice := ⟨26254095838, 26257398334, 88388038222, 88399682172, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206406 := by decide +kernel

def plan : Schedule 26254095838 26257398334 88388038222 88399682172 :=
  .leaf slice bounds.1

end Direct300.S7592
