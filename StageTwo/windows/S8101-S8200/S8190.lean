import Direct300.Schedule

namespace Direct300.S8190

def slice : Slice := ⟨28225732670, 28229024407, 95351119967, 95362763917, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205734 := by decide +kernel

def plan : Schedule 28225732670 28229024407 95351119967 95362763917 :=
  .leaf slice bounds.1

end Direct300.S8190
