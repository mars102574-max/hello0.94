import Direct300.Schedule

namespace Direct300.S1225

def slice : Slice := ⟨4611176924, 4614761073, 14247677525, 14259322534, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 224010 := by decide +kernel

def plan : Schedule 4611176924 4614761073 14247677525 14259322534 :=
  .leaf slice bounds.1

end Direct300.S1225
