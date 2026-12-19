import Direct300.Schedule

namespace Direct300.S2637

def slice : Slice := ⟨9572618870, 9576079242, 30690430839, 30702075849, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216274 := by decide +kernel

def plan : Schedule 9572618870 9576079242 30690430839 30702075849 :=
  .leaf slice bounds.1

end Direct300.S2637
