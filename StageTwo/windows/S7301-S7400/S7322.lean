import Direct300.Schedule

namespace Direct300.S7322

def slice : Slice := ⟨25361726986, 25365034645, 85244171882, 85255815834, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206729 := by decide +kernel

def plan : Schedule 25361726986 25365034645 85244171882 85255815834 :=
  .leaf slice bounds.1

end Direct300.S7322
