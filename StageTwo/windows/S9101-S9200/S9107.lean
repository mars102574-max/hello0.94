import Direct300.Schedule

namespace Direct300.S9107

def slice : Slice := ⟨31237278865, 31240555656, 106028621573, 106040265521, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204800 := by decide +kernel

def plan : Schedule 31237278865 31240555656 106028621573 106040265521 :=
  .leaf slice bounds.1

end Direct300.S9107
