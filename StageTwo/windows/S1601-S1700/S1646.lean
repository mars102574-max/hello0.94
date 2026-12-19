import Direct300.Schedule

namespace Direct300.S1646

def slice : Slice := ⟨6109325631, 6112861075, 19150226495, 19161871506, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220966 := by decide +kernel

def plan : Schedule 6109325631 6112861075 19150226495 19161871506 :=
  .leaf slice bounds.1

end Direct300.S1646
