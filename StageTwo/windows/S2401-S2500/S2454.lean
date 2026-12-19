import Direct300.Schedule

namespace Direct300.S2454

def slice : Slice := ⟨8938348900, 8941820525, 28559394114, 28571039121, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 216977 := by decide +kernel

def plan : Schedule 8938348900 8941820525 28559394114 28571039121 :=
  .leaf slice bounds.1

end Direct300.S2454
