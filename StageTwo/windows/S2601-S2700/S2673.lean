import Direct300.Schedule

namespace Direct300.S2673

def slice : Slice := ⟨9697155176, 9700613435, 31109651176, 31121296188, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 216142 := by decide +kernel

def plan : Schedule 9697155176 9700613435 31109651176 31121296188 :=
  .leaf slice bounds.1

end Direct300.S2673
