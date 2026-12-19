import Direct300.Schedule

namespace Direct300.S9380

def slice : Slice := ⟨32131277368, 32134550023, 109207419762, 109219063710, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204541 := by decide +kernel

def plan : Schedule 32131277368 32134550023 109207419762 109219063710 :=
  .leaf slice bounds.1

end Direct300.S9380
