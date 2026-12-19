import Direct300.Schedule

namespace Direct300.S7260

def slice : Slice := ⟨25156613949, 25159922823, 84522247019, 84533890970, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206805 := by decide +kernel

def plan : Schedule 25156613949 25159922823 84522247019 84533890970 :=
  .leaf slice bounds.1

end Direct300.S7260
