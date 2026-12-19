import Direct300.Schedule

namespace Direct300.S8329

def slice : Slice := ⟨28683119435, 28686408793, 96969628933, 96981272882, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205585 := by decide +kernel

def plan : Schedule 28683119435 28686408793 96969628933 96981272882 :=
  .leaf slice bounds.1

end Direct300.S8329
