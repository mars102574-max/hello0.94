import Direct300.Schedule

namespace Direct300.S5383

def slice : Slice := ⟨18907402751, 18910754915, 62666553986, 62678197934, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209511 := by decide +kernel

def plan : Schedule 18907402751 18910754915 62666553986 62678197934 :=
  .leaf slice bounds.1

end Direct300.S5383
