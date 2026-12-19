import Direct300.Schedule

namespace Direct300.S1795

def slice : Slice := ⟨6635051139, 6638572540, 20885332899, 20896977908, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220088 := by decide +kernel

def plan : Schedule 6635051139 6638572540 20885332899 20896977908 :=
  .leaf slice bounds.1

end Direct300.S1795
