import Direct300.Schedule

namespace Direct300.S2642

def slice : Slice := ⟨9589920138, 9593380215, 30748655884, 30760300896, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 216255 := by decide +kernel

def plan : Schedule 9589920138 9593380215 30748655884 30760300896 :=
  .leaf slice bounds.1

end Direct300.S2642
