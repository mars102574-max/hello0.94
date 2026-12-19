import Direct300.Schedule

namespace Direct300.S9037

def slice : Slice := ⟨31007865119, 31011142992, 105213545114, 105225189062, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204868 := by decide +kernel

def plan : Schedule 31007865119 31011142992 105213545114 105225189062 :=
  .leaf slice bounds.1

end Direct300.S9037
