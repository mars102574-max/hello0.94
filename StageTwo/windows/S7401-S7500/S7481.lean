import Direct300.Schedule

namespace Direct300.S7481

def slice : Slice := ⟨25887401632, 25890706226, 87095559837, 87107203787, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206538 := by decide +kernel

def plan : Schedule 25887401632 25890706226 87095559837 87107203787 :=
  .leaf slice bounds.1

end Direct300.S7481
