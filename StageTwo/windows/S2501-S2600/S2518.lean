import Direct300.Schedule

namespace Direct300.S2518

def slice : Slice := ⟨9160405183, 9163872772, 29304674716, 29316319725, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216725 := by decide +kernel

def plan : Schedule 9160405183 9163872772 29304674716 29316319725 :=
  .leaf slice bounds.1

end Direct300.S2518
