import Direct300.Schedule

namespace Direct300.S8543

def slice : Slice := ⟨29386659042, 29389944820, 99461434110, 99473078058, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205362 := by decide +kernel

def plan : Schedule 29386659042 29389944820 99461434110 99473078058 :=
  .leaf slice bounds.1

end Direct300.S8543
