import Direct300.Schedule

namespace Direct300.S1467

def slice : Slice := ⟨5474822102, 5478376372, 17065769807, 17077414816, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222142 := by decide +kernel

def plan : Schedule 5474822102 5478376372 17065769807 17077414816 :=
  .leaf slice bounds.1

end Direct300.S1467
