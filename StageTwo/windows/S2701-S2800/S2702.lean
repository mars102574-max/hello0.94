import Direct300.Schedule

namespace Direct300.S2702

def slice : Slice := ⟨9797421095, 9800877673, 31447356451, 31459001461, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216037 := by decide +kernel

def plan : Schedule 9797421095 9800877673 31447356451 31459001461 :=
  .leaf slice bounds.1

end Direct300.S2702
