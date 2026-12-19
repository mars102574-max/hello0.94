import Direct300.Schedule

namespace Direct300.S5628

def slice : Slice := ⟨19727882233, 19731227886, 65519321589, 65530965538, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209104 := by decide +kernel

def plan : Schedule 19727882233 19731227886 65519321589 65530965538 :=
  .leaf slice bounds.1

end Direct300.S5628
