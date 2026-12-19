import Direct300.Schedule

namespace Direct300.S2418

def slice : Slice := ⟨8813327545, 8816801492, 28140173773, 28151818783, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217122 := by decide +kernel

def plan : Schedule 8813327545 8816801492 28140173773 28151818783 :=
  .leaf slice bounds.1

end Direct300.S2418
