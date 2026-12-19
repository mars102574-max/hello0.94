import Direct300.Schedule

namespace Direct300.S9053

def slice : Slice := ⟨31060309230, 31063586856, 105399848303, 105411492256, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 204852 := by decide +kernel

def plan : Schedule 31060309230 31063586856 105399848303 105411492256 :=
  .leaf slice bounds.1

end Direct300.S9053
