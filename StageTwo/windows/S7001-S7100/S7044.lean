import Direct300.Schedule

namespace Direct300.S7044

def slice : Slice := ⟨24441430994, 24444744189, 82007153948, 82018797899, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207075 := by decide +kernel

def plan : Schedule 24441430994 24444744189 82007153948 82018797899 :=
  .leaf slice bounds.1

end Direct300.S7044
