import Direct300.Schedule

namespace Direct300.S2959

def slice : Slice := ⟨10683928982, 10687371475, 34440123875, 34451768884, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215156 := by decide +kernel

def plan : Schedule 10683928982 10687371475 34440123875 34451768884 :=
  .leaf slice bounds.1

end Direct300.S2959
