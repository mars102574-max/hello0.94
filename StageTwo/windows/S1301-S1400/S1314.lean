import Direct300.Schedule

namespace Direct300.S1314

def slice : Slice := ⟨4929645528, 4933217995, 15284083364, 15295728374, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223280 := by decide +kernel

def plan : Schedule 4929645528 4933217995 15284083364 15295728374 :=
  .leaf slice bounds.1

end Direct300.S1314
