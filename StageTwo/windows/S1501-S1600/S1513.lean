import Direct300.Schedule

namespace Direct300.S1513

def slice : Slice := ⟨5638203837, 5641753039, 17601440239, 17613085249, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221826 := by decide +kernel

def plan : Schedule 5638203837 5641753039 17601440239 17613085249 :=
  .leaf slice bounds.1

end Direct300.S1513
