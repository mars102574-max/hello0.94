import Direct300.Schedule

namespace Direct300.S1716

def slice : Slice := ⟨6356571586, 6360100267, 19965377156, 19977022165, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220543 := by decide +kernel

def plan : Schedule 6356571586 6360100267 19965377156 19977022165 :=
  .leaf slice bounds.1

end Direct300.S1716
