import Direct300.Schedule

namespace Direct300.S4626

def slice : Slice := ⟨16361572535, 16364947058, 53852084286, 53863728237, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210908 := by decide +kernel

def plan : Schedule 16361572535 16364947058 53852084286 53863728237 :=
  .leaf slice bounds.1

end Direct300.S4626
