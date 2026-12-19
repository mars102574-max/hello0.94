import Direct300.Schedule

namespace Direct300.S4133

def slice : Slice := ⟨14693790775, 14697182421, 48111364944, 48123009951, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211978 := by decide +kernel

def plan : Schedule 14693790775 14697182421 48111364944 48123009951 :=
  .leaf slice bounds.1

end Direct300.S4133
