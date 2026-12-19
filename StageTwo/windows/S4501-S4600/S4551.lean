import Direct300.Schedule

namespace Direct300.S4551

def slice : Slice := ⟨16108391314, 16111768266, 52978788079, 52990432030, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211060 := by decide +kernel

def plan : Schedule 16108391314 16111768266 52978788079 52990432030 :=
  .leaf slice bounds.1

end Direct300.S4551
