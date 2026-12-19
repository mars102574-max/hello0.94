import Direct300.Schedule

namespace Direct300.S5392

def slice : Slice := ⟨18937571251, 18940923170, 62771349531, 62782993479, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209495 := by decide +kernel

def plan : Schedule 18937571251 18940923170 62771349531 62782993479 :=
  .leaf slice bounds.1

end Direct300.S5392
