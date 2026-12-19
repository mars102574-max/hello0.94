import Direct300.Schedule

namespace Direct300.S2306

def slice : Slice := ⟨8423827040, 8427308457, 26835932716, 26847577726, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217589 := by decide +kernel

def plan : Schedule 8423827040 8427308457 26835932716 26847577726 :=
  .leaf slice bounds.1

end Direct300.S2306
