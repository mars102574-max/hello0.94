import Direct300.Schedule

namespace Direct300.S2315

def slice : Slice := ⟨8455157331, 8458638133, 26940737802, 26952382811, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217551 := by decide +kernel

def plan : Schedule 8455157331 8458638133 26940737802 26952382811 :=
  .leaf slice bounds.1

end Direct300.S2315
