import Direct300.Schedule

namespace Direct300.S0926

def slice : Slice := ⟨3533861274, 3537488670, 10769314373, 10780946346, 11631973⟩

theorem bounds : slice.Valid ∧ slice.pages = 226713 := by decide +kernel

def plan : Schedule 3533861274 3537488670 10769314373 10780946346 :=
  .leaf slice bounds.1

end Direct300.S0926
