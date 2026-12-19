import Direct300.Schedule

namespace Direct300.S1613

def slice : Slice := ⟨5992600136, 5996138877, 18765941184, 18777586193, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221172 := by decide +kernel

def plan : Schedule 5992600136 5996138877 18765941184 18777586193 :=
  .leaf slice bounds.1

end Direct300.S1613
