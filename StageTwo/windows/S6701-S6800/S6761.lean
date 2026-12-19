import Direct300.Schedule

namespace Direct300.S6761

def slice : Slice := ⟨23502967445, 23506286525, 78711916265, 78723560216, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207443 := by decide +kernel

def plan : Schedule 23502967445 23506286525 78711916265 78723560216 :=
  .leaf slice bounds.1

end Direct300.S6761
