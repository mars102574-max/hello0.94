import Direct300.Schedule

namespace Direct300.S2267

def slice : Slice := ⟨8287998062, 8291482173, 26381777349, 26393422359, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217757 := by decide +kernel

def plan : Schedule 8287998062 8291482173 26381777349 26393422359 :=
  .leaf slice bounds.1

end Direct300.S2267
