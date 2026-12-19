import Direct300.Schedule

namespace Direct300.S7535

def slice : Slice := ⟨26065822501, 26069126070, 87724333107, 87735977057, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206474 := by decide +kernel

def plan : Schedule 26065822501 26069126070 87724333107 87735977057 :=
  .leaf slice bounds.1

end Direct300.S7535
