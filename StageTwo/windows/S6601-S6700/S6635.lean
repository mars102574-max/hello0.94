import Direct300.Schedule

namespace Direct300.S6635

def slice : Slice := ⟨23084592164, 23087913950, 77244778640, 77256422591, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207612 := by decide +kernel

def plan : Schedule 23084592164 23087913950 77244778640 77256422591 :=
  .leaf slice bounds.1

end Direct300.S6635
