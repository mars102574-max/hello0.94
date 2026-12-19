import Direct300.Schedule

namespace Direct300.S6996

def slice : Slice := ⟨24282373670, 24285687845, 81448244375, 81459888326, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207136 := by decide +kernel

def plan : Schedule 24282373670 24285687845 81448244375 81459888326 :=
  .leaf slice bounds.1

end Direct300.S6996
