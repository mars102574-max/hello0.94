import Direct300.Schedule

namespace Direct300.S2079

def slice : Slice := ⟨7631707263, 7635205112, 24192515575, 24204160586, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218616 := by decide +kernel

def plan : Schedule 7631707263 7635205112 24192515575 24204160586 :=
  .leaf slice bounds.1

end Direct300.S2079
