import Direct300.Schedule

namespace Direct300.S2137

def slice : Slice := ⟨7834457082, 7837950553, 24867926123, 24879571132, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218342 := by decide +kernel

def plan : Schedule 7834457082 7837950553 24867926123 24879571132 :=
  .leaf slice bounds.1

end Direct300.S2137
