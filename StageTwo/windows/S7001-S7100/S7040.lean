import Direct300.Schedule

namespace Direct300.S7040

def slice : Slice := ⟨24428178012, 24431491288, 81960578151, 81972222101, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207080 := by decide +kernel

def plan : Schedule 24428178012 24431491288 81960578151 81972222101 :=
  .leaf slice bounds.1

end Direct300.S7040
