import Direct300.Schedule

namespace Direct300.S1358

def slice : Slice := ⟨5086715934, 5090282940, 15796463778, 15808108787, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222938 := by decide +kernel

def plan : Schedule 5086715934 5090282940 15796463778 15808108787 :=
  .leaf slice bounds.1

end Direct300.S1358
