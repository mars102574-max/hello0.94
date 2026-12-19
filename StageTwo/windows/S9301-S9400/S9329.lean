import Direct300.Schedule

namespace Direct300.S9329

def slice : Slice := ⟨31964352137, 31967625555, 108613578339, 108625222290, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204589 := by decide +kernel

def plan : Schedule 31964352137 31967625555 108613578339 108625222290 :=
  .leaf slice bounds.1

end Direct300.S9329
