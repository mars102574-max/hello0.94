import Direct300.Schedule

namespace Direct300.S7682

def slice : Slice := ⟨26551245675, 26554546494, 89435993669, 89447637619, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206302 := by decide +kernel

def plan : Schedule 26551245675 26554546494 89435993669 89447637619 :=
  .leaf slice bounds.1

end Direct300.S7682
