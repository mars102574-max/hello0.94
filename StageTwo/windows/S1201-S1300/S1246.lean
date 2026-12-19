import Direct300.Schedule

namespace Direct300.S1246

def slice : Slice := ⟨4686415580, 4689996891, 14492222722, 14503867732, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223832 := by decide +kernel

def plan : Schedule 4686415580 4689996891 14492222722 14503867732 :=
  .leaf slice bounds.1

end Direct300.S1246
