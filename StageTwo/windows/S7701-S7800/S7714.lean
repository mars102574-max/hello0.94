import Direct300.Schedule

namespace Direct300.S7714

def slice : Slice := ⟨26656862711, 26660162939, 89808600049, 89820243999, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206265 := by decide +kernel

def plan : Schedule 26656862711 26660162939 89808600049 89820243999 :=
  .leaf slice bounds.1

end Direct300.S7714
