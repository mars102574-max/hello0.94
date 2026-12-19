import Direct300.Schedule

namespace Direct300.S5635

def slice : Slice := ⟨19751301261, 19754646732, 65600829237, 65612473185, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209092 := by decide +kernel

def plan : Schedule 19751301261 19754646732 65600829237 65612473185 :=
  .leaf slice bounds.1

end Direct300.S5635
