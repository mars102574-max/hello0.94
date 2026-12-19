import Direct300.Schedule

namespace Direct300.S1503

def slice : Slice := ⟨5602705844, 5606256134, 17484990145, 17496635156, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 221894 := by decide +kernel

def plan : Schedule 5602705844 5606256134 17484990145 17496635156 :=
  .leaf slice bounds.1

end Direct300.S1503
