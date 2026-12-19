import Direct300.Schedule

namespace Direct300.S1443

def slice : Slice := ⟨5389485799, 5393042783, 16786289580, 16797934590, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222312 := by decide +kernel

def plan : Schedule 5389485799 5393042783 16786289580 16797934590 :=
  .leaf slice bounds.1

end Direct300.S1443
