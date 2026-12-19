import Direct300.Schedule

namespace Direct300.S2516

def slice : Slice := ⟨9153469818, 9156937532, 29281384695, 29293029707, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 216733 := by decide +kernel

def plan : Schedule 9153469818 9156937532 29281384695 29293029707 :=
  .leaf slice bounds.1

end Direct300.S2516
