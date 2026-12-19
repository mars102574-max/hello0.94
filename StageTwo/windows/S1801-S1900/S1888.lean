import Direct300.Schedule

namespace Direct300.S1888

def slice : Slice := ⟨6962163803, 6965677070, 21968318775, 21979963786, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219580 := by decide +kernel

def plan : Schedule 6962163803 6965677070 21968318775 21979963786 :=
  .leaf slice bounds.1

end Direct300.S1888
