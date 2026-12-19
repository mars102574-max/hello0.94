import Direct300.Schedule

namespace Direct300.S4016

def slice : Slice := ⟨14296715027, 14300110986, 46748898839, 46760543850, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212248 := by decide +kernel

def plan : Schedule 14296715027 14300110986 46748898839 46760543850 :=
  .leaf slice bounds.1

end Direct300.S4016
