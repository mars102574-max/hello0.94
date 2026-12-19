import Direct300.Schedule

namespace Direct300.S2903

def slice : Slice := ⟨10491065498, 10494510943, 33788003347, 33799648353, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 215341 := by decide +kernel

def plan : Schedule 10491065498 10494510943 33788003347 33799648353 :=
  .leaf slice bounds.1

end Direct300.S2903
