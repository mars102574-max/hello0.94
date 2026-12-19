import Direct300.Schedule

namespace Direct300.S2169

def slice : Slice := ⟨7946211459, 7949702570, 25240566423, 25252211436, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 218195 := by decide +kernel

def plan : Schedule 7946211459 7949702570 25240566423 25252211436 :=
  .leaf slice bounds.1

end Direct300.S2169
