import Direct300.Schedule

namespace Direct300.S2669

def slice : Slice := ⟨9683321560, 9686780052, 31063071140, 31074716150, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216156 := by decide +kernel

def plan : Schedule 9683321560 9686780052 31063071140 31074716150 :=
  .leaf slice bounds.1

end Direct300.S2669
