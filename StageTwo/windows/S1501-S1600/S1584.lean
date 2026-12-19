import Direct300.Schedule

namespace Direct300.S1584

def slice : Slice := ⟨5889932397, 5893474097, 18428235910, 18439880917, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 221357 := by decide +kernel

def plan : Schedule 5889932397 5893474097 18428235910 18439880917 :=
  .leaf slice bounds.1

end Direct300.S1584
