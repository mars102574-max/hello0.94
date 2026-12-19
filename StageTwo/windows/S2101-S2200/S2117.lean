import Direct300.Schedule

namespace Direct300.S2117

def slice : Slice := ⟨7764571997, 7768066962, 24635025937, 24646670944, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 218436 := by decide +kernel

def plan : Schedule 7764571997 7768066962 24635025937 24646670944 :=
  .leaf slice bounds.1

end Direct300.S2117
