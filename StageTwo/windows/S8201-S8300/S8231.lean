import Direct300.Schedule

namespace Direct300.S8231

def slice : Slice := ⟨28360679740, 28363970771, 95828521892, 95840165843, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205690 := by decide +kernel

def plan : Schedule 28360679740 28363970771 95828521892 95840165843 :=
  .leaf slice bounds.1

end Direct300.S8231
