import Direct300.Schedule

namespace Direct300.S0716

def slice : Slice := ⟨2767630682, 2771302590, 8326600755, 8338232724, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 229495 := by decide +kernel

def plan : Schedule 2767630682 2771302590 8326600755 8338232724 :=
  .leaf slice bounds.1

end Direct300.S0716
