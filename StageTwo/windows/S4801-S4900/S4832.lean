import Direct300.Schedule

namespace Direct300.S4832

def slice : Slice := ⟨17056057078, 17059425144, 56250737862, 56262381813, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210505 := by decide +kernel

def plan : Schedule 17056057078 17059425144 56250737862 56262381813 :=
  .leaf slice bounds.1

end Direct300.S4832
