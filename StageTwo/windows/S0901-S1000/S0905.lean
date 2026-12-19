import Direct300.Schedule

namespace Direct300.S0905

def slice : Slice := ⟨3457642944, 3461274267, 10525043013, 10536674983, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 226958 := by decide +kernel

def plan : Schedule 3457642944 3461274267 10525043013 10536674983 :=
  .leaf slice bounds.1

end Direct300.S0905
