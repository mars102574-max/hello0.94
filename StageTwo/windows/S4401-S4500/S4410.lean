import Direct300.Schedule

namespace Direct300.S4410

def slice : Slice := ⟨15631910325, 15635291963, 51336991213, 51348635164, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211353 := by decide +kernel

def plan : Schedule 15631910325 15635291963 51336991213 51348635164 :=
  .leaf slice bounds.1

end Direct300.S4410
