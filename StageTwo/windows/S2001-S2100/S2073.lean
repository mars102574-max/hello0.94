import Direct300.Schedule

namespace Direct300.S2073

def slice : Slice := ⟨7610718560, 7614216869, 24122645519, 24134290528, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218645 := by decide +kernel

def plan : Schedule 7610718560 7614216869 24122645519 24134290528 :=
  .leaf slice bounds.1

end Direct300.S2073
