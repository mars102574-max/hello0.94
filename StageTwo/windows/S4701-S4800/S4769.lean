import Direct300.Schedule

namespace Direct300.S4769

def slice : Slice := ⟨16843806944, 16847176952, 55517169049, 55528812999, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210626 := by decide +kernel

def plan : Schedule 16843806944 16847176952 55517169049 55528812999 :=
  .leaf slice bounds.1

end Direct300.S4769
