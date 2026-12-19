import Direct300.Schedule

namespace Direct300.S2394

def slice : Slice := ⟨8729933246, 8733408762, 27860693545, 27872338558, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 217220 := by decide +kernel

def plan : Schedule 8729933246 8733408762 27860693545 27872338558 :=
  .leaf slice bounds.1

end Direct300.S2394
