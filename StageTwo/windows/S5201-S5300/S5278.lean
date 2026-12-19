import Direct300.Schedule

namespace Direct300.S5278

def slice : Slice := ⟨18555272875, 18558627930, 61443939296, 61455583250, 11643954⟩

theorem bounds : slice.Valid ∧ slice.pages = 209691 := by decide +kernel

def plan : Schedule 18555272875 18558627930 61443939296 61455583250 :=
  .leaf slice bounds.1

end Direct300.S5278
