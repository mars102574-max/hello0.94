import Direct300.Schedule

namespace Direct300.S4867

def slice : Slice := ⟨17173921197, 17177288195, 56658276092, 56669920042, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210438 := by decide +kernel

def plan : Schedule 17173921197 17177288195 56658276092 56669920042 :=
  .leaf slice bounds.1

end Direct300.S4867
