import Direct300.Schedule

namespace Direct300.S6674

def slice : Slice := ⟨23214125766, 23217446709, 77698892666, 77710536619, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 207559 := by decide +kernel

def plan : Schedule 23214125766 23217446709 77698892666 77710536619 :=
  .leaf slice bounds.1

end Direct300.S6674
