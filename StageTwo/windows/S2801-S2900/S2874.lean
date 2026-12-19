import Direct300.Schedule

namespace Direct300.S2874

def slice : Slice := ⟨10391124309, 10394571308, 33450298073, 33461943082, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215438 := by decide +kernel

def plan : Schedule 10391124309 10394571308 33450298073 33461943082 :=
  .leaf slice bounds.1

end Direct300.S2874
