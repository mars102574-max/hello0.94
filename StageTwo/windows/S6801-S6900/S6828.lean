import Direct300.Schedule

namespace Direct300.S6828

def slice : Slice := ⟨23725298915, 23728616577, 79492060876, 79503704825, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207354 := by decide +kernel

def plan : Schedule 23725298915 23728616577 79492060876 79503704825 :=
  .leaf slice bounds.1

end Direct300.S6828
