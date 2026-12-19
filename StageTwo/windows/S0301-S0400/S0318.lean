import Direct300.Schedule

namespace Direct300.S0318

def slice : Slice := ⟨1280272092, 1284101076, 3694699927, 3706360193, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 239312 := by decide +kernel

def plan : Schedule 1280272092 1284101076 3694699927 3706360193 :=
  .leaf slice bounds.1

end Direct300.S0318
