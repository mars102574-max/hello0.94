import Direct300.Schedule

namespace Direct300.S1354

def slice : Slice := ⟨5072446690, 5076014184, 15749883741, 15761528749, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 222969 := by decide +kernel

def plan : Schedule 5072446690 5076014184 15749883741 15761528749 :=
  .leaf slice bounds.1

end Direct300.S1354
