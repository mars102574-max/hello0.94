import Direct300.Schedule

namespace Direct300.S1660

def slice : Slice := ⟨6158812874, 6162346940, 19313256627, 19324901636, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220880 := by decide +kernel

def plan : Schedule 6158812874 6162346940 19313256627 19324901636 :=
  .leaf slice bounds.1

end Direct300.S1660
