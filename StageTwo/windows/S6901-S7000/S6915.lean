import Direct300.Schedule

namespace Direct300.S6915

def slice : Slice := ⟨24013857198, 24017173043, 80505084474, 80516728424, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207241 := by decide +kernel

def plan : Schedule 24013857198 24017173043 80505084474 80516728424 :=
  .leaf slice bounds.1

end Direct300.S6915
