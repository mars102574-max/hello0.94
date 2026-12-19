import Direct300.Schedule

namespace Direct300.S1041

def slice : Slice := ⟨3949852167, 3953459646, 12106990883, 12118622850, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 225468 := by decide +kernel

def plan : Schedule 3949852167 3953459646 12106990883 12118622850 :=
  .leaf slice bounds.1

end Direct300.S1041
