import Direct300.Schedule

namespace Direct300.S7183

def slice : Slice := ⟨24901771372, 24905081770, 83625662916, 83637306868, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206900 := by decide +kernel

def plan : Schedule 24901771372 24905081770 83625662916 83637306868 :=
  .leaf slice bounds.1

end Direct300.S7183
