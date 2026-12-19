import Direct300.Schedule

namespace Direct300.S7628

def slice : Slice := ⟨26372973892, 26376275714, 88807220402, 88818864352, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206364 := by decide +kernel

def plan : Schedule 26372973892 26376275714 88807220402 88818864352 :=
  .leaf slice bounds.1

end Direct300.S7628
