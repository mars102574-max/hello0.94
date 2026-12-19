import Direct300.Schedule

namespace Direct300.S1984

def slice : Slice := ⟨7299056263, 7302561578, 23086239681, 23097884690, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219083 := by decide +kernel

def plan : Schedule 7299056263 7302561578 23086239681 23097884690 :=
  .leaf slice bounds.1

end Direct300.S1984
