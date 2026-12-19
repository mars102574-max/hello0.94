import Direct300.Schedule

namespace Direct300.S7045

def slice : Slice := ⟨24444744189, 24448057363, 82018797899, 82030441847, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207074 := by decide +kernel

def plan : Schedule 24444744189 24448057363 82018797899 82030441847 :=
  .leaf slice bounds.1

end Direct300.S7045
