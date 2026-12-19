import Direct300.Schedule

namespace Direct300.S4132

def slice : Slice := ⟨14690399092, 14693790775, 48099719934, 48111364944, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211981 := by decide +kernel

def plan : Schedule 14690399092 14693790775 48099719934 48111364944 :=
  .leaf slice bounds.1

end Direct300.S4132
