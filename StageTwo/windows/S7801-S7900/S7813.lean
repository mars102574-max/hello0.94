import Direct300.Schedule

namespace Direct300.S7813

def slice : Slice := ⟨26983496275, 26986794691, 90961351041, 90972994992, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206151 := by decide +kernel

def plan : Schedule 26983496275 26986794691 90961351041 90972994992 :=
  .leaf slice bounds.1

end Direct300.S7813
