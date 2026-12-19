import Direct300.Schedule

namespace Direct300.S0777

def slice : Slice := ⟨2991182668, 2994840311, 9036150902, 9047782870, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 228603 := by decide +kernel

def plan : Schedule 2991182668 2994840311 9036150902 9047782870 :=
  .leaf slice bounds.1

end Direct300.S0777
