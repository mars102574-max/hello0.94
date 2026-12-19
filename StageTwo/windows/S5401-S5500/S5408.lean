import Direct300.Schedule

namespace Direct300.S5408

def slice : Slice := ⟨18991198706, 18994550191, 62957652722, 62969296670, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209468 := by decide +kernel

def plan : Schedule 18991198706 18994550191 62957652722 62969296670 :=
  .leaf slice bounds.1

end Direct300.S5408
