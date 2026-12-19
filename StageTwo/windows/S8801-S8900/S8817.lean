import Direct300.Schedule

namespace Direct300.S8817

def slice : Slice := ⟨30286352233, 30289633567, 102651876246, 102663520194, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205084 := by decide +kernel

def plan : Schedule 30286352233 30289633567 102651876246 102663520194 :=
  .leaf slice bounds.1

end Direct300.S8817
