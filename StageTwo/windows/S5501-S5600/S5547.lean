import Direct300.Schedule

namespace Direct300.S5547

def slice : Slice := ⟨19456797713, 19460145484, 64576161689, 64587805638, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209236 := by decide +kernel

def plan : Schedule 19456797713 19460145484 64576161689 64587805638 :=
  .leaf slice bounds.1

end Direct300.S5547
