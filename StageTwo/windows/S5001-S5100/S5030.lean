import Direct300.Schedule

namespace Direct300.S5030

def slice : Slice := ⟨17722345577, 17725707712, 58556239844, 58567883794, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210134 := by decide +kernel

def plan : Schedule 17722345577 17725707712 58556239844 58567883794 :=
  .leaf slice bounds.1

end Direct300.S5030
