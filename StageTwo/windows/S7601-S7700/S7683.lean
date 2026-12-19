import Direct300.Schedule

namespace Direct300.S7683

def slice : Slice := ⟨26554546494, 26557847294, 89447637619, 89459281567, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206300 := by decide +kernel

def plan : Schedule 26554546494 26557847294 89447637619 89459281567 :=
  .leaf slice bounds.1

end Direct300.S7683
