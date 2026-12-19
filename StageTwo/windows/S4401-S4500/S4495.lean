import Direct300.Schedule

namespace Direct300.S4495

def slice : Slice := ⟨15919229651, 15922608445, 52326726911, 52338370863, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 211175 := by decide +kernel

def plan : Schedule 15919229651 15922608445 52326726911 52338370863 :=
  .leaf slice bounds.1

end Direct300.S4495
