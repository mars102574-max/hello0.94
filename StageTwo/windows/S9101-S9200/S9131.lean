import Direct300.Schedule

namespace Direct300.S9131

def slice : Slice := ⟨31315917608, 31319194031, 106308076358, 106319720309, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204777 := by decide +kernel

def plan : Schedule 31315917608 31319194031 106308076358 106319720309 :=
  .leaf slice bounds.1

end Direct300.S9131
