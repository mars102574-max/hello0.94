import Direct300.Schedule

namespace Direct300.S7534

def slice : Slice := ⟨26062518913, 26065822501, 87712689158, 87724333107, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206475 := by decide +kernel

def plan : Schedule 26062518913 26065822501 87712689158 87724333107 :=
  .leaf slice bounds.1

end Direct300.S7534
