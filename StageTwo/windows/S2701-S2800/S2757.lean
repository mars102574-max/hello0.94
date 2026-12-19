import Direct300.Schedule

namespace Direct300.S2757

def slice : Slice := ⟨9987447967, 9990901411, 32087831970, 32099476977, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 215841 := by decide +kernel

def plan : Schedule 9987447967 9990901411 32087831970 32099476977 :=
  .leaf slice bounds.1

end Direct300.S2757
