import Direct300.Schedule

namespace Direct300.S6620

def slice : Slice := ⟨23034762770, 23038084882, 77070119401, 77081763351, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207632 := by decide +kernel

def plan : Schedule 23034762770 23038084882 77070119401 77081763351 :=
  .leaf slice bounds.1

end Direct300.S6620
