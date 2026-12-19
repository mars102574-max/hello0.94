import Direct300.Schedule

namespace Direct300.S2224

def slice : Slice := ⟨8138114857, 8141601998, 25881041944, 25892686954, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217947 := by decide +kernel

def plan : Schedule 8138114857 8141601998 25881041944 25892686954 :=
  .leaf slice bounds.1

end Direct300.S2224
