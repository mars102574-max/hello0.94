import Direct300.Schedule

namespace Direct300.S6718

def slice : Slice := ⟨23360226873, 23363546870, 78211226443, 78222870394, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207500 := by decide +kernel

def plan : Schedule 23360226873 23363546870 78211226443 78222870394 :=
  .leaf slice bounds.1

end Direct300.S6718
