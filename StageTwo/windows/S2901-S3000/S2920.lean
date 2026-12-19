import Direct300.Schedule

namespace Direct300.S2920

def slice : Slice := ⟨10549630846, 10553075389, 33985968507, 33997613516, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215284 := by decide +kernel

def plan : Schedule 10549630846 10553075389 33985968507 33997613516 :=
  .leaf slice bounds.1

end Direct300.S2920
