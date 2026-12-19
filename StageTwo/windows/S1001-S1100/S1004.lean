import Direct300.Schedule

namespace Direct300.S1004

def slice : Slice := ⟨3816259614, 3819873228, 11676608006, 11688239975, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225851 := by decide +kernel

def plan : Schedule 3816259614 3819873228 11676608006 11688239975 :=
  .leaf slice bounds.1

end Direct300.S1004
