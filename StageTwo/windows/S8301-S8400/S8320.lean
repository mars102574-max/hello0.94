import Direct300.Schedule

namespace Direct300.S8320

def slice : Slice := ⟨28653514451, 28656803962, 96864833390, 96876477340, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205595 := by decide +kernel

def plan : Schedule 28653514451 28656803962 96864833390 96876477340 :=
  .leaf slice bounds.1

end Direct300.S8320
