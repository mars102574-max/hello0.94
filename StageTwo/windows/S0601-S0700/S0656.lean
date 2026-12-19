import Direct300.Schedule

namespace Direct300.S0656

def slice : Slice := ⟨2546854166, 2550541464, 7628682578, 7640314548, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 230457 := by decide +kernel

def plan : Schedule 2546854166 2550541464 7628682578 7640314548 :=
  .leaf slice bounds.1

end Direct300.S0656
