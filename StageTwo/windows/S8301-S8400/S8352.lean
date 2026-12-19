import Direct300.Schedule

namespace Direct300.S8352

def slice : Slice := ⟨28758770380, 28762059349, 97237439770, 97249083721, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205561 := by decide +kernel

def plan : Schedule 28758770380 28762059349 97237439770 97249083721 :=
  .leaf slice bounds.1

end Direct300.S8352
