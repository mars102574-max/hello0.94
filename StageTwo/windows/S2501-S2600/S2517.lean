import Direct300.Schedule

namespace Direct300.S2517

def slice : Slice := ⟨9156937532, 9160405183, 29293029707, 29304674716, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216729 := by decide +kernel

def plan : Schedule 9156937532 9160405183 29293029707 29304674716 :=
  .leaf slice bounds.1

end Direct300.S2517
