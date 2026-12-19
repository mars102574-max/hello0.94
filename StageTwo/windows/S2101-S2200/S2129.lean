import Direct300.Schedule

namespace Direct300.S2129

def slice : Slice := ⟨7806506635, 7810000702, 24774766047, 24786411057, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218380 := by decide +kernel

def plan : Schedule 7806506635 7810000702 24774766047 24786411057 :=
  .leaf slice bounds.1

end Direct300.S2129
