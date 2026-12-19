import Direct300.Schedule

namespace Direct300.S0235

def slice : Slice := ⟨960149658, 964036993, 2726897827, 2738558093, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 242959 := by decide +kernel

def plan : Schedule 960149658 964036993 2726897827 2738558093 :=
  .leaf slice bounds.1

end Direct300.S0235
