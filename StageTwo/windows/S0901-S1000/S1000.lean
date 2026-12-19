import Direct300.Schedule

namespace Direct300.S1000

def slice : Slice := ⟨3801803465, 3805417756, 11630080128, 11641712095, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 225894 := by decide +kernel

def plan : Schedule 3801803465 3805417756 11630080128 11641712095 :=
  .leaf slice bounds.1

end Direct300.S1000
