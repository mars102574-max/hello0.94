import Direct300.Schedule

namespace Direct300.S8542

def slice : Slice := ⟨29383373247, 29386659042, 99449790159, 99461434110, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205363 := by decide +kernel

def plan : Schedule 29383373247 29386659042 99449790159 99461434110 :=
  .leaf slice bounds.1

end Direct300.S8542
