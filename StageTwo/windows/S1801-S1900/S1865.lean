import Direct300.Schedule

namespace Direct300.S1865

def slice : Slice := ⟨6881335075, 6884850312, 21700483559, 21712128569, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219703 := by decide +kernel

def plan : Schedule 6881335075 6884850312 21700483559 21712128569 :=
  .leaf slice bounds.1

end Direct300.S1865
