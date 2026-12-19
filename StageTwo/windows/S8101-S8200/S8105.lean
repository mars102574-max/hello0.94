import Direct300.Schedule

namespace Direct300.S8105

def slice : Slice := ⟨27945871679, 27949164892, 94361384268, 94373028217, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205826 := by decide +kernel

def plan : Schedule 27945871679 27949164892 94361384268 94373028217 :=
  .leaf slice bounds.1

end Direct300.S8105
