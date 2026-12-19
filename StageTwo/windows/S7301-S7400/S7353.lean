import Direct300.Schedule

namespace Direct300.S7353

def slice : Slice := ⟨25464255347, 25467562403, 85605134315, 85616778265, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206691 := by decide +kernel

def plan : Schedule 25464255347 25467562403 85605134315 85616778265 :=
  .leaf slice bounds.1

end Direct300.S7353
