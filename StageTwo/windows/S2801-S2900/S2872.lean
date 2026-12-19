import Direct300.Schedule

namespace Direct300.S2872

def slice : Slice := ⟨10384230149, 10387677256, 33427008054, 33438653064, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215445 := by decide +kernel

def plan : Schedule 10384230149 10387677256 33427008054 33438653064 :=
  .leaf slice bounds.1

end Direct300.S2872
