import Direct300.Schedule

namespace Direct300.S2775

def slice : Slice := ⟨10049601366, 10053053800, 32297442138, 32309087147, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215778 := by decide +kernel

def plan : Schedule 10049601366 10053053800 32297442138 32309087147 :=
  .leaf slice bounds.1

end Direct300.S2775
