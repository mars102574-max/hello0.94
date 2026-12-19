import Direct300.Schedule

namespace Direct300.S0836

def slice : Slice := ⟨3206610981, 3210255946, 9722437110, 9734069080, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227811 := by decide +kernel

def plan : Schedule 3206610981 3210255946 9722437110 9734069080 :=
  .leaf slice bounds.1

end Direct300.S0836
