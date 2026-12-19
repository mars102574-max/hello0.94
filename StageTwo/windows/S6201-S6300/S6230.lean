import Direct300.Schedule

namespace Direct300.S6230

def slice : Slice := ⟨21737443999, 21740774878, 72528979131, 72540623082, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208180 := by decide +kernel

def plan : Schedule 21737443999 21740774878 72528979131 72540623082 :=
  .leaf slice bounds.1

end Direct300.S6230
