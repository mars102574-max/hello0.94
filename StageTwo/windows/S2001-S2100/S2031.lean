import Direct300.Schedule

namespace Direct300.S2031

def slice : Slice := ⟨7463719644, 7467221218, 23633555122, 23645200133, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218849 := by decide +kernel

def plan : Schedule 7463719644 7467221218 23633555122 23645200133 :=
  .leaf slice bounds.1

end Direct300.S2031
