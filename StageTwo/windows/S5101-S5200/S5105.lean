import Direct300.Schedule

namespace Direct300.S5105

def slice : Slice := ⟨17974424775, 17977784729, 59429536051, 59441179999, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209998 := by decide +kernel

def plan : Schedule 17974424775 17977784729 59429536051 59441179999 :=
  .leaf slice bounds.1

end Direct300.S5105
