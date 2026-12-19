import Direct300.Schedule

namespace Direct300.S2687

def slice : Slice := ⟨9745565498, 9749022943, 31272681309, 31284326320, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216091 := by decide +kernel

def plan : Schedule 9745565498 9749022943 31272681309 31284326320 :=
  .leaf slice bounds.1

end Direct300.S2687
