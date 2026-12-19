import Direct300.Schedule

namespace Direct300.S5997

def slice : Slice := ⟨20960707067, 20964043473, 69815938920, 69827582871, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208526 := by decide +kernel

def plan : Schedule 20960707067 20964043473 69815938920 69827582871 :=
  .leaf slice bounds.1

end Direct300.S5997
