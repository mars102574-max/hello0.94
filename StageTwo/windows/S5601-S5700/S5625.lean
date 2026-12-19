import Direct300.Schedule

namespace Direct300.S5625

def slice : Slice := ⟨19717845118, 19721190849, 65484389741, 65496033691, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209109 := by decide +kernel

def plan : Schedule 19717845118 19721190849 65484389741 65496033691 :=
  .leaf slice bounds.1

end Direct300.S5625
