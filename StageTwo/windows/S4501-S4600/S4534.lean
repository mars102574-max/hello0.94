import Direct300.Schedule

namespace Direct300.S4534

def slice : Slice := ⟨16050978134, 16054355642, 52780840941, 52792484889, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211095 := by decide +kernel

def plan : Schedule 16050978134 16054355642 52780840941 52792484889 :=
  .leaf slice bounds.1

end Direct300.S4534
