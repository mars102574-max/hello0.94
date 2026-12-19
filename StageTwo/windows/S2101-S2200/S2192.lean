import Direct300.Schedule

namespace Direct300.S2192

def slice : Slice := ⟨8026488557, 8029977994, 25508401643, 25520046651, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218090 := by decide +kernel

def plan : Schedule 8026488557 8029977994 25508401643 25520046651 :=
  .leaf slice bounds.1

end Direct300.S2192
