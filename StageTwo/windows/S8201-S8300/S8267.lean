import Direct300.Schedule

namespace Direct300.S8267

def slice : Slice := ⟨28479146035, 28482436449, 96247704071, 96259348021, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205651 := by decide +kernel

def plan : Schedule 28479146035 28482436449 96247704071 96259348021 :=
  .leaf slice bounds.1

end Direct300.S8267
