import Direct300.Schedule

namespace Direct300.S1815

def slice : Slice := ⟨6705462150, 6708981764, 21118233087, 21129878097, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219976 := by decide +kernel

def plan : Schedule 6705462150 6708981764 21118233087 21129878097 :=
  .leaf slice bounds.1

end Direct300.S1815
