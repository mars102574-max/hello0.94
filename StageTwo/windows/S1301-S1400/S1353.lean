import Direct300.Schedule

namespace Direct300.S1353

def slice : Slice := ⟨5068879073, 5072446690, 15738238729, 15749883741, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 222977 := by decide +kernel

def plan : Schedule 5068879073 5072446690 15738238729 15749883741 :=
  .leaf slice bounds.1

end Direct300.S1353
