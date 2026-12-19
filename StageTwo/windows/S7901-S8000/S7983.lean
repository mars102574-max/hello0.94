import Direct300.Schedule

namespace Direct300.S7983

def slice : Slice := ⟨27543967894, 27547263255, 92940822442, 92952466389, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205961 := by decide +kernel

def plan : Schedule 27543967894 27547263255 92940822442 92952466389 :=
  .leaf slice bounds.1

end Direct300.S7983
