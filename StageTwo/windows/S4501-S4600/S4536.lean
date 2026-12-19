import Direct300.Schedule

namespace Direct300.S4536

def slice : Slice := ⟨16057733117, 16061110560, 52804128838, 52815772790, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 211091 := by decide +kernel

def plan : Schedule 16057733117 16061110560 52804128838 52815772790 :=
  .leaf slice bounds.1

end Direct300.S4536
