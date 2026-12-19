import Direct300.Schedule

namespace Direct300.S2134

def slice : Slice := ⟨7823976224, 7827469918, 24832991097, 24844636106, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218356 := by decide +kernel

def plan : Schedule 7823976224 7827469918 24832991097 24844636106 :=
  .leaf slice bounds.1

end Direct300.S2134
