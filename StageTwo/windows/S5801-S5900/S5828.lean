import Direct300.Schedule

namespace Direct300.S5828

def slice : Slice := ⟨20396503066, 20399843628, 67848111471, 67859755421, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208786 := by decide +kernel

def plan : Schedule 20396503066 20399843628 67848111471 67859755421 :=
  .leaf slice bounds.1

end Direct300.S5828
