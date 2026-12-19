import Direct300.Schedule

namespace Direct300.S0939

def slice : Slice := ⟨3581003075, 3584628087, 10920529980, 10932161948, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 226564 := by decide +kernel

def plan : Schedule 3581003075 3584628087 10920529980 10932161948 :=
  .leaf slice bounds.1

end Direct300.S0939
