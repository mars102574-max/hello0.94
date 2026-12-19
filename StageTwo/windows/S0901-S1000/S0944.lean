import Direct300.Schedule

namespace Direct300.S0944

def slice : Slice := ⟨3599126320, 3602750425, 10978689828, 10990321796, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 226507 := by decide +kernel

def plan : Schedule 3599126320 3602750425 10978689828 10990321796 :=
  .leaf slice bounds.1

end Direct300.S0944
