import Direct300.Schedule

namespace Direct300.S2164

def slice : Slice := ⟨7928754809, 7932246286, 25182341379, 25193986389, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218218 := by decide +kernel

def plan : Schedule 7928754809 7932246286 25182341379 25193986389 :=
  .leaf slice bounds.1

end Direct300.S2164
