import Direct300.Schedule

namespace Direct300.S2344

def slice : Slice := ⟨8556073043, 8559551882, 27278443074, 27290088084, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217428 := by decide +kernel

def plan : Schedule 8556073043 8559551882 27278443074 27290088084 :=
  .leaf slice bounds.1

end Direct300.S2344
