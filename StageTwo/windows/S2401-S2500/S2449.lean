import Direct300.Schedule

namespace Direct300.S2449

def slice : Slice := ⟨8920989811, 8924461757, 28501169064, 28512814074, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216997 := by decide +kernel

def plan : Schedule 8920989811 8924461757 28501169064 28512814074 :=
  .leaf slice bounds.1

end Direct300.S2449
