import Direct300.Schedule

namespace Direct300.S8136

def slice : Slice := ⟨28047953175, 28051245848, 94722346699, 94733990650, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205793 := by decide +kernel

def plan : Schedule 28047953175 28051245848 94722346699 94733990650 :=
  .leaf slice bounds.1

end Direct300.S8136
