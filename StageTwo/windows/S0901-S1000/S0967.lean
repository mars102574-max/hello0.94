import Direct300.Schedule

namespace Direct300.S0967

def slice : Slice := ⟨3682435375, 3686055374, 11246225130, 11257857097, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 226250 := by decide +kernel

def plan : Schedule 3682435375 3686055374 11246225130 11257857097 :=
  .leaf slice bounds.1

end Direct300.S0967
