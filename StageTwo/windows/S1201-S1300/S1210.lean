import Direct300.Schedule

namespace Direct300.S1210

def slice : Slice := ⟨4557398243, 4560984452, 14073002384, 14084647394, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 224139 := by decide +kernel

def plan : Schedule 4557398243 4560984452 14073002384 14084647394 :=
  .leaf slice bounds.1

end Direct300.S1210
