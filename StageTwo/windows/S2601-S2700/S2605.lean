import Direct300.Schedule

namespace Direct300.S2605

def slice : Slice := ⟨9461855598, 9465317875, 30317790537, 30329435547, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216393 := by decide +kernel

def plan : Schedule 9461855598 9465317875 30317790537 30329435547 :=
  .leaf slice bounds.1

end Direct300.S2605
