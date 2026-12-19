import Direct300.Schedule

namespace Direct300.S0217

def slice : Slice := ⟨890030817, 893933821, 2517013034, 2528673298, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 243938 := by decide +kernel

def plan : Schedule 890030817 893933821 2517013034 2528673298 :=
  .leaf slice bounds.1

end Direct300.S0217
