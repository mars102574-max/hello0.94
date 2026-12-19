import Direct300.Schedule

namespace Direct300.S2237

def slice : Slice := ⟨8183442146, 8186928364, 26032427068, 26044072076, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217889 := by decide +kernel

def plan : Schedule 8183442146 8186928364 26032427068 26044072076 :=
  .leaf slice bounds.1

end Direct300.S2237
