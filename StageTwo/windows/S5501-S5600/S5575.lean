import Direct300.Schedule

namespace Direct300.S5575

def slice : Slice := ⟨19550525362, 19553872397, 64902192271, 64913836219, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209190 := by decide +kernel

def plan : Schedule 19550525362 19553872397 64902192271 64913836219 :=
  .leaf slice bounds.1

end Direct300.S5575
