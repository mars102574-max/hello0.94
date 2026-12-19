import Direct300.Schedule

namespace Direct300.S4218

def slice : Slice := ⟨14981952148, 14985340744, 49101190745, 49112835753, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211788 := by decide +kernel

def plan : Schedule 14981952148 14985340744 49101190745 49112835753 :=
  .leaf slice bounds.1

end Direct300.S4218
