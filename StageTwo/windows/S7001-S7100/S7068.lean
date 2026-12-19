import Direct300.Schedule

namespace Direct300.S7068

def slice : Slice := ⟨24520942061, 24524254768, 82286608735, 82298252683, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207045 := by decide +kernel

def plan : Schedule 24520942061 24524254768 82286608735 82298252683 :=
  .leaf slice bounds.1

end Direct300.S7068
