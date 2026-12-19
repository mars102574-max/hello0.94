import Direct300.Schedule

namespace Direct300.S0442

def slice : Slice := ⟨1750684112, 1754442420, 5139441079, 5151073048, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 234895 := by decide +kernel

def plan : Schedule 1750684112 1754442420 5139441079 5151073048 :=
  .leaf slice bounds.1

end Direct300.S0442
