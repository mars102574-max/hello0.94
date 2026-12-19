import Direct300.Schedule

namespace Direct300.S5276

def slice : Slice := ⟨18548562684, 18551917794, 61420651400, 61432295350, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209695 := by decide +kernel

def plan : Schedule 18548562684 18551917794 61420651400 61432295350 :=
  .leaf slice bounds.1

end Direct300.S5276
