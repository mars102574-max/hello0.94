import Direct300.Schedule

namespace Direct300.S7804

def slice : Slice := ⟨26953809714, 26957108293, 90856555498, 90868199445, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206162 := by decide +kernel

def plan : Schedule 26953809714 26957108293 90856555498 90868199445 :=
  .leaf slice bounds.1

end Direct300.S7804
