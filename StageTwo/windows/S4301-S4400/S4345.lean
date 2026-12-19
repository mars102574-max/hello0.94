import Direct300.Schedule

namespace Direct300.S4345

def slice : Slice := ⟨15412022955, 15415407116, 50580106940, 50591751950, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211511 := by decide +kernel

def plan : Schedule 15412022955 15415407116 50580106940 50591751950 :=
  .leaf slice bounds.1

end Direct300.S4345
