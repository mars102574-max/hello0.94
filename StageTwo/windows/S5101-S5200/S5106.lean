import Direct300.Schedule

namespace Direct300.S5106

def slice : Slice := ⟨17977784729, 17981144655, 59441179999, 59452823950, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209996 := by decide +kernel

def plan : Schedule 17977784729 17981144655 59441179999 59452823950 :=
  .leaf slice bounds.1

end Direct300.S5106
