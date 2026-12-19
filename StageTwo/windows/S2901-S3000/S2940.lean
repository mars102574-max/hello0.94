import Direct300.Schedule

namespace Direct300.S2940

def slice : Slice := ⟨10618511672, 10621955160, 34218868696, 34230513705, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215218 := by decide +kernel

def plan : Schedule 10618511672 10621955160 34218868696 34230513705 :=
  .leaf slice bounds.1

end Direct300.S2940
