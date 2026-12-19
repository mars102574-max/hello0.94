import Direct300.Schedule

namespace Direct300.S2387

def slice : Slice := ⟨8705602796, 8709078772, 27779178480, 27790823490, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217249 := by decide +kernel

def plan : Schedule 8705602796 8709078772 27779178480 27790823490 :=
  .leaf slice bounds.1

end Direct300.S2387
