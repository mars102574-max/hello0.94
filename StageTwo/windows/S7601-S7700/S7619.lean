import Direct300.Schedule

namespace Direct300.S7619

def slice : Slice := ⟨26343256650, 26346558640, 88702424857, 88714068806, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206375 := by decide +kernel

def plan : Schedule 26343256650 26346558640 88702424857 88714068806 :=
  .leaf slice bounds.1

end Direct300.S7619
