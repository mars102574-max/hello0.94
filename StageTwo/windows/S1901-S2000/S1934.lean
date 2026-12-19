import Direct300.Schedule

namespace Direct300.S1934

def slice : Slice := ⟨7123686745, 7127196147, 22503989211, 22515634218, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 219338 := by decide +kernel

def plan : Schedule 7123686745 7127196147 22503989211 22515634218 :=
  .leaf slice bounds.1

end Direct300.S1934
