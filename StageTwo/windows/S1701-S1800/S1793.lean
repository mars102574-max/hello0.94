import Direct300.Schedule

namespace Direct300.S1793

def slice : Slice := ⟨6628008066, 6631529647, 20862042881, 20873687889, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220099 := by decide +kernel

def plan : Schedule 6628008066 6631529647 20862042881 20873687889 :=
  .leaf slice bounds.1

end Direct300.S1793
