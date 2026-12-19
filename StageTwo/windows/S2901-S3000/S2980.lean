import Direct300.Schedule

namespace Direct300.S2980

def slice : Slice := ⟨10756210410, 10759651812, 34684669071, 34696314081, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215088 := by decide +kernel

def plan : Schedule 10756210410 10759651812 34684669071 34696314081 :=
  .leaf slice bounds.1

end Direct300.S2980
