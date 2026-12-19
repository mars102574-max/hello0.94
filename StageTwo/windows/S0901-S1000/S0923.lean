import Direct300.Schedule

namespace Direct300.S0923

def slice : Slice := ⟨3522977979, 3526605929, 10734418465, 10746050434, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226747 := by decide +kernel

def plan : Schedule 3522977979 3526605929 10734418465 10746050434 :=
  .leaf slice bounds.1

end Direct300.S0923
