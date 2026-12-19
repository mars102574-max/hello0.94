import Direct300.Schedule

namespace Direct300.S1492

def slice : Slice := ⟨5563645440, 5567196934, 17356895042, 17368540050, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 221969 := by decide +kernel

def plan : Schedule 5563645440 5567196934 17356895042 17368540050 :=
  .leaf slice bounds.1

end Direct300.S1492
