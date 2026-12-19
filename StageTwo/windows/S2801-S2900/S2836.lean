import Direct300.Schedule

namespace Direct300.S2836

def slice : Slice := ⟨10260098232, 10263547293, 33007787714, 33019432724, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215567 := by decide +kernel

def plan : Schedule 10260098232 10263547293 33007787714 33019432724 :=
  .leaf slice bounds.1

end Direct300.S2836
