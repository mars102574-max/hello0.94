import Direct300.Schedule

namespace Direct300.S7373

def slice : Slice := ⟨25530392770, 25533699438, 85838013302, 85849657253, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206667 := by decide +kernel

def plan : Schedule 25530392770 25533699438 85838013302 85849657253 :=
  .leaf slice bounds.1

end Direct300.S7373
