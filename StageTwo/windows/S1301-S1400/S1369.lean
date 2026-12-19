import Direct300.Schedule

namespace Direct300.S1369

def slice : Slice := ⟨5125946314, 5129511985, 15924558882, 15936203892, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222855 := by decide +kernel

def plan : Schedule 5125946314 5129511985 15924558882 15936203892 :=
  .leaf slice bounds.1

end Direct300.S1369
