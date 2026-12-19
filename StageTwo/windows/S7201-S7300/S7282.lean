import Direct300.Schedule

namespace Direct300.S7282

def slice : Slice := ⟨25229404620, 25232713061, 84778413908, 84790057858, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206778 := by decide +kernel

def plan : Schedule 25229404620 25232713061 84778413908 84790057858 :=
  .leaf slice bounds.1

end Direct300.S7282
