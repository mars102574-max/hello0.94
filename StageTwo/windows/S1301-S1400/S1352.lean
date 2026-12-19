import Direct300.Schedule

namespace Direct300.S1352

def slice : Slice := ⟨5065311334, 5068879073, 15726593721, 15738238729, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 222984 := by decide +kernel

def plan : Schedule 5065311334 5068879073 15726593721 15738238729 :=
  .leaf slice bounds.1

end Direct300.S1352
