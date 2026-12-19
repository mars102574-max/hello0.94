import Direct300.Schedule

namespace Direct300.S1963

def slice : Slice := ⟨7225425948, 7228932966, 22841694484, 22853339494, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219189 := by decide +kernel

def plan : Schedule 7225425948 7228932966 22841694484 22853339494 :=
  .leaf slice bounds.1

end Direct300.S1963
