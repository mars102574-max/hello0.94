import Direct300.Schedule

namespace Direct300.S2756

def slice : Slice := ⟨9983994466, 9987447967, 32076186961, 32087831970, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215844 := by decide +kernel

def plan : Schedule 9983994466 9987447967 32076186961 32087831970 :=
  .leaf slice bounds.1

end Direct300.S2756
