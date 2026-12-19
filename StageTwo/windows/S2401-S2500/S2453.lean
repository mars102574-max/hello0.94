import Direct300.Schedule

namespace Direct300.S2453

def slice : Slice := ⟨8934877210, 8938348900, 28547749103, 28559394114, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216981 := by decide +kernel

def plan : Schedule 8934877210 8938348900 28547749103 28559394114 :=
  .leaf slice bounds.1

end Direct300.S2453
