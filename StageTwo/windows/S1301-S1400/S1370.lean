import Direct300.Schedule

namespace Direct300.S1370

def slice : Slice := ⟨5129511985, 5133077535, 15936203892, 15947848900, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 222847 := by decide +kernel

def plan : Schedule 5129511985 5133077535 15936203892 15947848900 :=
  .leaf slice bounds.1

end Direct300.S1370
