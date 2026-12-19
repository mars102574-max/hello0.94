import Direct300.Schedule

namespace Direct300.S1511

def slice : Slice := ⟨5631105108, 5634654527, 17578150220, 17589795231, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 221839 := by decide +kernel

def plan : Schedule 5631105108 5634654527 17578150220 17589795231 :=
  .leaf slice bounds.1

end Direct300.S1511
