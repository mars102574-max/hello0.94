import Direct300.Schedule

namespace Direct300.S0189

def slice : Slice := ⟨780377952, 784304458, 2190584341, 2202232854, 11648513⟩

theorem bounds : slice.Valid ∧ slice.pages = 245407 := by decide +kernel

def plan : Schedule 780377952 784304458 2190584341 2202232854 :=
  .leaf slice bounds.1

end Direct300.S0189
