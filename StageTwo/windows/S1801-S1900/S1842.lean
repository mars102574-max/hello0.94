import Direct300.Schedule

namespace Direct300.S1842

def slice : Slice := ⟨6800460705, 6803977940, 21432648341, 21444293353, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 219828 := by decide +kernel

def plan : Schedule 6800460705 6803977940 21432648341 21444293353 :=
  .leaf slice bounds.1

end Direct300.S1842
