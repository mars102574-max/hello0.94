import Direct300.Schedule

namespace Direct300.S4768

def slice : Slice := ⟨16840436906, 16843806944, 55505525104, 55517169049, 11643945⟩

theorem bounds : slice.Valid ∧ slice.pages = 210628 := by decide +kernel

def plan : Schedule 16840436906 16843806944 55505525104 55517169049 :=
  .leaf slice bounds.1

end Direct300.S4768
