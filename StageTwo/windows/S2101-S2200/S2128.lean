import Direct300.Schedule

namespace Direct300.S2128

def slice : Slice := ⟨7803012494, 7806506635, 24763121039, 24774766047, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218384 := by decide +kernel

def plan : Schedule 7803012494 7806506635 24763121039 24774766047 :=
  .leaf slice bounds.1

end Direct300.S2128
