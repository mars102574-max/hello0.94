import Direct300.Schedule

namespace Direct300.S9194

def slice : Slice := ⟨31522302303, 31525577762, 107041645171, 107053289122, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204717 := by decide +kernel

def plan : Schedule 31522302303 31525577762 107041645171 107053289122 :=
  .leaf slice bounds.1

end Direct300.S9194
