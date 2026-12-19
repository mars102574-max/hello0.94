import Direct300.Schedule

namespace Direct300.S2054

def slice : Slice := ⟨7544236032, 7547735809, 23901390342, 23913035351, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218737 := by decide +kernel

def plan : Schedule 7544236032 7547735809 23901390342 23913035351 :=
  .leaf slice bounds.1

end Direct300.S2054
