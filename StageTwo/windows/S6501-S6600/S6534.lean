import Direct300.Schedule

namespace Direct300.S6534

def slice : Slice := ⟨22748979386, 22752303382, 76068739753, 76080383703, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207750 := by decide +kernel

def plan : Schedule 22748979386 22752303382 76068739753 76080383703 :=
  .leaf slice bounds.1

end Direct300.S6534
