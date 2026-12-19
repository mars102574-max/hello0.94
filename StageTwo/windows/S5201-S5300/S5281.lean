import Direct300.Schedule

namespace Direct300.S5281

def slice : Slice := ⟨18565337954, 18568692925, 61478871145, 61490515096, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209686 := by decide +kernel

def plan : Schedule 18565337954 18568692925 61478871145 61490515096 :=
  .leaf slice bounds.1

end Direct300.S5281
