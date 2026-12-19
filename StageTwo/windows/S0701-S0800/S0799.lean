import Direct300.Schedule

namespace Direct300.S0799

def slice : Slice := ⟨3071599663, 3075252460, 9292054232, 9303686203, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 228300 := by decide +kernel

def plan : Schedule 3071599663 3075252460 9292054232 9303686203 :=
  .leaf slice bounds.1

end Direct300.S0799
