import Direct300.Schedule

namespace Direct300.S8353

def slice : Slice := ⟨28762059349, 28765348300, 97249083721, 97260727670, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205560 := by decide +kernel

def plan : Schedule 28762059349 28765348300 97249083721 97260727670 :=
  .leaf slice bounds.1

end Direct300.S8353
