import Direct300.Schedule

namespace Direct300.S0203

def slice : Slice := ⟨835290788, 839207004, 2353769306, 2365429571, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 244764 := by decide +kernel

def plan : Schedule 835290788 839207004 2353769306 2365429571 :=
  .leaf slice bounds.1

end Direct300.S0203
