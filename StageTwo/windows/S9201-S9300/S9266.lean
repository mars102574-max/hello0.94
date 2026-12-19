import Direct300.Schedule

namespace Direct300.S9266

def slice : Slice := ⟨31758096495, 31761370862, 107880009527, 107891653479, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204648 := by decide +kernel

def plan : Schedule 31758096495 31761370862 107880009527 107891653479 :=
  .leaf slice bounds.1

end Direct300.S9266
