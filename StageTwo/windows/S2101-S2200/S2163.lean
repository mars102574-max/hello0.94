import Direct300.Schedule

namespace Direct300.S2163

def slice : Slice := ⟨7925263259, 7928754809, 25170696370, 25182341379, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218222 := by decide +kernel

def plan : Schedule 7925263259 7928754809 25170696370 25182341379 :=
  .leaf slice bounds.1

end Direct300.S2163
