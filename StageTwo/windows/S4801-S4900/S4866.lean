import Direct300.Schedule

namespace Direct300.S4866

def slice : Slice := ⟨17170554168, 17173921197, 56646632141, 56658276092, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210440 := by decide +kernel

def plan : Schedule 17170554168 17173921197 56646632141 56658276092 :=
  .leaf slice bounds.1

end Direct300.S4866
