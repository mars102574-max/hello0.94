import Direct300.Schedule

namespace Direct300.S7707

def slice : Slice := ⟨26633760600, 26637060957, 89727092403, 89738736353, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206273 := by decide +kernel

def plan : Schedule 26633760600 26637060957 89727092403 89738736353 :=
  .leaf slice bounds.1

end Direct300.S7707
