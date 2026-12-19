import Direct300.Schedule

namespace Direct300.S6753

def slice : Slice := ⟨23476414045, 23479733295, 78618764671, 78630408622, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207454 := by decide +kernel

def plan : Schedule 23476414045 23479733295 78618764671 78630408622 :=
  .leaf slice bounds.1

end Direct300.S6753
