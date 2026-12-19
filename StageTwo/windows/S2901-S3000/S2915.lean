import Direct300.Schedule

namespace Direct300.S2915

def slice : Slice := ⟨10532407336, 10535852144, 33927743458, 33939388468, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215301 := by decide +kernel

def plan : Schedule 10532407336 10535852144 33927743458 33939388468 :=
  .leaf slice bounds.1

end Direct300.S2915
