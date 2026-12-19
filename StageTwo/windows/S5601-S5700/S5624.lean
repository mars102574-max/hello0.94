import Direct300.Schedule

namespace Direct300.S5624

def slice : Slice := ⟨19714499361, 19717845118, 65472745792, 65484389741, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209110 := by decide +kernel

def plan : Schedule 19714499361 19717845118 65472745792 65484389741 :=
  .leaf slice bounds.1

end Direct300.S5624
