import Direct300.Schedule

namespace Direct300.S1983

def slice : Slice := ⟨7295550867, 7299056263, 23074594671, 23086239681, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219088 := by decide +kernel

def plan : Schedule 7295550867 7299056263 23074594671 23086239681 :=
  .leaf slice bounds.1

end Direct300.S1983
