import Direct300.Schedule

namespace Direct300.S5717

def slice : Slice := ⟨20025544337, 20028887701, 66555633087, 66567277038, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208961 := by decide +kernel

def plan : Schedule 20025544337 20028887701 66555633087 66567277038 :=
  .leaf slice bounds.1

end Direct300.S5717
