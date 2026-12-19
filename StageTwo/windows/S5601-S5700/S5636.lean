import Direct300.Schedule

namespace Direct300.S5636

def slice : Slice := ⟨19754646732, 19757992178, 65612473185, 65624117134, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209091 := by decide +kernel

def plan : Schedule 19754646732 19757992178 65612473185 65624117134 :=
  .leaf slice bounds.1

end Direct300.S5636
