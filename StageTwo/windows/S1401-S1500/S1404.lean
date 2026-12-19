import Direct300.Schedule

namespace Direct300.S1404

def slice : Slice := ⟨5250673553, 5254235053, 16332134211, 16343779221, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222594 := by decide +kernel

def plan : Schedule 5250673553 5254235053 16332134211 16343779221 :=
  .leaf slice bounds.1

end Direct300.S1404
