import Direct300.Schedule

namespace Direct300.S2974

def slice : Slice := ⟨10735560912, 10739002625, 34614799016, 34626444026, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215108 := by decide +kernel

def plan : Schedule 10735560912 10739002625 34614799016 34626444026 :=
  .leaf slice bounds.1

end Direct300.S2974
