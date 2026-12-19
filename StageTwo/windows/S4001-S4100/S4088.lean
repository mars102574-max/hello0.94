import Direct300.Schedule

namespace Direct300.S4088

def slice : Slice := ⟨14541128971, 14544522261, 47587339517, 47598984529, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212081 := by decide +kernel

def plan : Schedule 14541128971 14544522261 47587339517 47598984529 :=
  .leaf slice bounds.1

end Direct300.S4088
