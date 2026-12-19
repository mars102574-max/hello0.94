import Direct300.Schedule

namespace Direct300.S8742

def slice : Slice := ⟨30040206570, 30043489106, 101778580039, 101790223990, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205159 := by decide +kernel

def plan : Schedule 30040206570 30043489106 101778580039 101790223990 :=
  .leaf slice bounds.1

end Direct300.S8742
