import Direct300.Schedule

namespace Direct300.S2972

def slice : Slice := ⟨10728677331, 10732119147, 34591508998, 34603154005, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 215114 := by decide +kernel

def plan : Schedule 10728677331 10732119147 34591508998 34603154005 :=
  .leaf slice bounds.1

end Direct300.S2972
