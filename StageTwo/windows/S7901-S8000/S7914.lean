import Direct300.Schedule

namespace Direct300.S7914

def slice : Slice := ⟨27316544912, 27319841504, 92137389933, 92149033879, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206037 := by decide +kernel

def plan : Schedule 27316544912 27319841504 92137389933 92149033879 :=
  .leaf slice bounds.1

end Direct300.S7914
