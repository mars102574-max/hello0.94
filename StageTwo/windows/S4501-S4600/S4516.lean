import Direct300.Schedule

namespace Direct300.S4516

def slice : Slice := ⟨15990177372, 15993555471, 52571249852, 52582893798, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 211132 := by decide +kernel

def plan : Schedule 15990177372 15993555471 52571249852 52582893798 :=
  .leaf slice bounds.1

end Direct300.S4516
