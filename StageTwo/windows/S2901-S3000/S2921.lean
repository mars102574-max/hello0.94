import Direct300.Schedule

namespace Direct300.S2921

def slice : Slice := ⟨10553075389, 10556519879, 33997613516, 34009258525, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215281 := by decide +kernel

def plan : Schedule 10553075389 10556519879 33997613516 34009258525 :=
  .leaf slice bounds.1

end Direct300.S2921
