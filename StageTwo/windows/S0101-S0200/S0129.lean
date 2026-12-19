import Direct300.Schedule

namespace Direct300.S0129

def slice : Slice := ⟨542577322, 546581655, 1491673527, 1503322042, 11648515⟩

theorem bounds : slice.Valid ∧ slice.pages = 250271 := by decide +kernel

def plan : Schedule 542577322 546581655 1491673527 1503322042 :=
  .leaf slice bounds.1

end Direct300.S0129
