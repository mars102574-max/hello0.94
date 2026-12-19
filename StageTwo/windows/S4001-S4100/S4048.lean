import Direct300.Schedule

namespace Direct300.S4048

def slice : Slice := ⟨14405367186, 14408761952, 47121539140, 47133184150, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212173 := by decide +kernel

def plan : Schedule 14405367186 14408761952 47121539140 47133184150 :=
  .leaf slice bounds.1

end Direct300.S4048
