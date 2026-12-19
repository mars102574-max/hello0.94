import Direct300.Schedule

namespace Direct300.S0906

def slice : Slice := ⟨3461274267, 3464905400, 10536674983, 10548306950, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 226946 := by decide +kernel

def plan : Schedule 3461274267 3464905400 10536674983 10548306950 :=
  .leaf slice bounds.1

end Direct300.S0906
