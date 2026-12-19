import Direct300.Schedule

namespace Direct300.S1948

def slice : Slice := ⟨7172810859, 7176319106, 22667019340, 22678664350, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219266 := by decide +kernel

def plan : Schedule 7172810859 7176319106 22667019340 22678664350 :=
  .leaf slice bounds.1

end Direct300.S1948
