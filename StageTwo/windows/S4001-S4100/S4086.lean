import Direct300.Schedule

namespace Direct300.S4086

def slice : Slice := ⟨14534342283, 14537735646, 47564049500, 47575694511, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212086 := by decide +kernel

def plan : Schedule 14534342283 14537735646 47564049500 47575694511 :=
  .leaf slice bounds.1

end Direct300.S4086
