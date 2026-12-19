import Direct300.Schedule

namespace Direct300.S1619

def slice : Slice := ⟨6013831069, 6017369205, 18835811240, 18847456250, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221134 := by decide +kernel

def plan : Schedule 6013831069 6017369205 18835811240 18847456250 :=
  .leaf slice bounds.1

end Direct300.S1619
