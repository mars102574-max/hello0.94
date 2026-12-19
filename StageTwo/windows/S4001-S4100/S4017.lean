import Direct300.Schedule

namespace Direct300.S4017

def slice : Slice := ⟨14300110986, 14303506907, 46760543850, 46772188859, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212246 := by decide +kernel

def plan : Schedule 14300110986 14303506907 46760543850 46772188859 :=
  .leaf slice bounds.1

end Direct300.S4017
