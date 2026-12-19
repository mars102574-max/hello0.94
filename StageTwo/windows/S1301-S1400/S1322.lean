import Direct300.Schedule

namespace Direct300.S1322

def slice : Slice := ⟨4958221730, 4961793189, 15377243440, 15388888449, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223217 := by decide +kernel

def plan : Schedule 4958221730 4961793189 15377243440 15388888449 :=
  .leaf slice bounds.1

end Direct300.S1322
