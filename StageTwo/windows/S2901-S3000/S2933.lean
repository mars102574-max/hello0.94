import Direct300.Schedule

namespace Direct300.S2933

def slice : Slice := ⟨10594405782, 10597849638, 34137353629, 34148998637, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215241 := by decide +kernel

def plan : Schedule 10594405782 10597849638 34137353629 34148998637 :=
  .leaf slice bounds.1

end Direct300.S2933
