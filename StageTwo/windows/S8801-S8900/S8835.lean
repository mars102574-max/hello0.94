import Direct300.Schedule

namespace Direct300.S8835

def slice : Slice := ⟨30345413814, 30348694862, 102861467333, 102873111283, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205066 := by decide +kernel

def plan : Schedule 30345413814 30348694862 102861467333 102873111283 :=
  .leaf slice bounds.1

end Direct300.S8835
