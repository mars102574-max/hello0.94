import Direct300.Schedule

namespace Direct300.S0996

def slice : Slice := ⟨3787344596, 3790959569, 11583552247, 11595184218, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 225936 := by decide +kernel

def plan : Schedule 3787344596 3790959569 11583552247 11595184218 :=
  .leaf slice bounds.1

end Direct300.S0996
