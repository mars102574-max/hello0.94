import Direct300.Schedule

namespace Direct300.S2662

def slice : Slice := ⟨9659110483, 9662569384, 30981556074, 30993201084, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216182 := by decide +kernel

def plan : Schedule 9659110483 9662569384 30981556074 30993201084 :=
  .leaf slice bounds.1

end Direct300.S2662
