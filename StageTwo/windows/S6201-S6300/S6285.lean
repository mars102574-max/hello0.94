import Direct300.Schedule

namespace Direct300.S6285

def slice : Slice := ⟨21920607934, 21923937541, 73169396349, 73181040299, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208101 := by decide +kernel

def plan : Schedule 21920607934 21923937541 73169396349 73181040299 :=
  .leaf slice bounds.1

end Direct300.S6285
