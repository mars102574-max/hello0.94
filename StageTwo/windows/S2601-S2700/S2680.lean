import Direct300.Schedule

namespace Direct300.S2680

def slice : Slice := ⟨9721361761, 9724819612, 31191166242, 31202811252, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216116 := by decide +kernel

def plan : Schedule 9721361761 9724819612 31191166242 31202811252 :=
  .leaf slice bounds.1

end Direct300.S2680
