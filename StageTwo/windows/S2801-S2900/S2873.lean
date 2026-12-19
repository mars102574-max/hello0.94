import Direct300.Schedule

namespace Direct300.S2873

def slice : Slice := ⟨10387677256, 10391124309, 33438653064, 33450298073, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215441 := by decide +kernel

def plan : Schedule 10387677256 10391124309 33438653064 33450298073 :=
  .leaf slice bounds.1

end Direct300.S2873
