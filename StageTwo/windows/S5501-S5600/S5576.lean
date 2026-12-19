import Direct300.Schedule

namespace Direct300.S5576

def slice : Slice := ⟨19553872397, 19557219406, 64913836219, 64925480169, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209189 := by decide +kernel

def plan : Schedule 19553872397 19557219406 64913836219 64925480169 :=
  .leaf slice bounds.1

end Direct300.S5576
