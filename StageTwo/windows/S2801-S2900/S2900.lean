import Direct300.Schedule

namespace Direct300.S2900

def slice : Slice := ⟨10480728840, 10484174446, 33753068317, 33764713327, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215351 := by decide +kernel

def plan : Schedule 10480728840 10484174446 33753068317 33764713327 :=
  .leaf slice bounds.1

end Direct300.S2900
