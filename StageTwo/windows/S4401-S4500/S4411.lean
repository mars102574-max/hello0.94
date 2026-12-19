import Direct300.Schedule

namespace Direct300.S4411

def slice : Slice := ⟨15635291963, 15638673567, 51348635164, 51360279114, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211351 := by decide +kernel

def plan : Schedule 15635291963 15638673567 51348635164 51360279114 :=
  .leaf slice bounds.1

end Direct300.S4411
