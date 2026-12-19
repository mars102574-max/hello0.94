import Direct300.Schedule

namespace Direct300.S2291

def slice : Slice := ⟨8371597555, 8375080002, 26661257577, 26672902586, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217653 := by decide +kernel

def plan : Schedule 8371597555 8375080002 26661257577 26672902586 :=
  .leaf slice bounds.1

end Direct300.S2291
