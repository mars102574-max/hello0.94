import Direct300.Schedule

namespace Direct300.S5322

def slice : Slice := ⟨18702869019, 18706222854, 61956273073, 61967917020, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209615 := by decide +kernel

def plan : Schedule 18702869019 18706222854 61956273073 61967917020 :=
  .leaf slice bounds.1

end Direct300.S5322
