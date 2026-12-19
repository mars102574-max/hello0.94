import Direct300.Schedule

namespace Direct300.S2419

def slice : Slice := ⟨8816801492, 8820275374, 28151818783, 28163463793, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217118 := by decide +kernel

def plan : Schedule 8816801492 8820275374 28151818783 28163463793 :=
  .leaf slice bounds.1

end Direct300.S2419
