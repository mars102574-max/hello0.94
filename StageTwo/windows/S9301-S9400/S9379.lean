import Direct300.Schedule

namespace Direct300.S9379

def slice : Slice := ⟨32128004697, 32131277368, 109195775810, 109207419762, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204542 := by decide +kernel

def plan : Schedule 32128004697 32131277368 109195775810 109207419762 :=
  .leaf slice bounds.1

end Direct300.S9379
