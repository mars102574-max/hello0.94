import Direct300.Schedule

namespace Direct300.S4566

def slice : Slice := ⟨16159042159, 16162418621, 53153447321, 53165091269, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211029 := by decide +kernel

def plan : Schedule 16159042159 16162418621 53153447321 53165091269 :=
  .leaf slice bounds.1

end Direct300.S4566
