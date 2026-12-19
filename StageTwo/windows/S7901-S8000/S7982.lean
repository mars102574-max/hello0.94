import Direct300.Schedule

namespace Direct300.S7982

def slice : Slice := ⟨27540672514, 27543967894, 92929178491, 92940822442, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205962 := by decide +kernel

def plan : Schedule 27540672514 27543967894 92929178491 92940822442 :=
  .leaf slice bounds.1

end Direct300.S7982
