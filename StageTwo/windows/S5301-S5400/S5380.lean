import Direct300.Schedule

namespace Direct300.S5380

def slice : Slice := ⟨18897346094, 18900698340, 62631622137, 62643266086, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209516 := by decide +kernel

def plan : Schedule 18897346094 18900698340 62631622137 62643266086 :=
  .leaf slice bounds.1

end Direct300.S5380
