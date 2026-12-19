import Direct300.Schedule

namespace Direct300.S5393

def slice : Slice := ⟨18940923170, 18944275063, 62782993479, 62794637431, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209494 := by decide +kernel

def plan : Schedule 18940923170 18944275063 62782993479 62794637431 :=
  .leaf slice bounds.1

end Direct300.S5393
