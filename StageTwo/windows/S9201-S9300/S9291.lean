import Direct300.Schedule

namespace Direct300.S9291

def slice : Slice := ⟨31839951125, 31843225114, 108171108264, 108182752214, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204625 := by decide +kernel

def plan : Schedule 31839951125 31843225114 108171108264 108182752214 :=
  .leaf slice bounds.1

end Direct300.S9291
