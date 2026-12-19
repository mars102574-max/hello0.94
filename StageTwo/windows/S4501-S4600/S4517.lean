import Direct300.Schedule

namespace Direct300.S4517

def slice : Slice := ⟨15993555471, 15996933538, 52582893798, 52594537749, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211130 := by decide +kernel

def plan : Schedule 15993555471 15996933538 52582893798 52594537749 :=
  .leaf slice bounds.1

end Direct300.S4517
