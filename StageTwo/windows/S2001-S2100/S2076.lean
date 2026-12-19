import Direct300.Schedule

namespace Direct300.S2076

def slice : Slice := ⟨7621213257, 7624711336, 24157580548, 24169225558, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218630 := by decide +kernel

def plan : Schedule 7621213257 7624711336 24157580548 24169225558 :=
  .leaf slice bounds.1

end Direct300.S2076
