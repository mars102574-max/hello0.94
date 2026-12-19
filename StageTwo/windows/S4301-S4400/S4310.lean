import Direct300.Schedule

namespace Direct300.S4310

def slice : Slice := ⟨15293555600, 15296940969, 50172531612, 50184176622, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211586 := by decide +kernel

def plan : Schedule 15293555600 15296940969 50172531612 50184176622 :=
  .leaf slice bounds.1

end Direct300.S4310
