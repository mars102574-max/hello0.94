import Direct300.Schedule

namespace Direct300.S8334

def slice : Slice := ⟨28699566055, 28702855328, 97027848680, 97039492630, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205580 := by decide +kernel

def plan : Schedule 28699566055 28702855328 97027848680 97039492630 :=
  .leaf slice bounds.1

end Direct300.S8334
