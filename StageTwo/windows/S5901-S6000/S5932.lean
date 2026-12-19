import Direct300.Schedule

namespace Direct300.S5932

def slice : Slice := ⟨20743788563, 20747126552, 69059082210, 69070726160, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208625 := by decide +kernel

def plan : Schedule 20743788563 20747126552 69059082210 69070726160 :=
  .leaf slice bounds.1

end Direct300.S5932
