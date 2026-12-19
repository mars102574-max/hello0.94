import Direct300.Schedule

namespace Direct300.S1640

def slice : Slice := ⟨6088110891, 6091646929, 19080356436, 19092001446, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221003 := by decide +kernel

def plan : Schedule 6088110891 6091646929 19080356436 19092001446 :=
  .leaf slice bounds.1

end Direct300.S1640
