import Direct300.Schedule

namespace Direct300.S0661

def slice : Slice := ⟨2565287970, 2568973927, 7686842427, 7698474395, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 230373 := by decide +kernel

def plan : Schedule 2565287970 2568973927 7686842427 7698474395 :=
  .leaf slice bounds.1

end Direct300.S0661
