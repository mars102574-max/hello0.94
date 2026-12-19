import Direct300.Schedule

namespace Direct300.S5218

def slice : Slice := ⟨18353918512, 18357275246, 60745302332, 60756946283, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209796 := by decide +kernel

def plan : Schedule 18353918512 18357275246 60745302332 60756946283 :=
  .leaf slice bounds.1

end Direct300.S5218
