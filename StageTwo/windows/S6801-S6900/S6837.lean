import Direct300.Schedule

namespace Direct300.S6837

def slice : Slice := ⟨23755157119, 23758474592, 79596856422, 79608500370, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207343 := by decide +kernel

def plan : Schedule 23755157119 23758474592 79596856422 79608500370 :=
  .leaf slice bounds.1

end Direct300.S6837
