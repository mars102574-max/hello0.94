import Direct300.Schedule

namespace Direct300.S6251

def slice : Slice := ⟨21807387579, 21810717971, 72773502068, 72785146020, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208150 := by decide +kernel

def plan : Schedule 21807387579 21810717971 72773502068 72785146020 :=
  .leaf slice bounds.1

end Direct300.S6251
