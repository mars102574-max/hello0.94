import Direct300.Schedule

namespace Direct300.S1271

def slice : Slice := ⟨4775908464, 4779486464, 14783347957, 14794992969, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 223625 := by decide +kernel

def plan : Schedule 4775908464 4779486464 14783347957 14794992969 :=
  .leaf slice bounds.1

end Direct300.S1271
