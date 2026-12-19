import Direct300.Schedule

namespace Direct300.S6144

def slice : Slice := ⟨21450901063, 21454233955, 71527599484, 71539243432, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208306 := by decide +kernel

def plan : Schedule 21450901063 21454233955 71527599484 71539243432 :=
  .leaf slice bounds.1

end Direct300.S6144
