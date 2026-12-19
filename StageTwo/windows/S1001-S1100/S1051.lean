import Direct300.Schedule

namespace Direct300.S1051

def slice : Slice := ⟨3985919673, 3989525536, 12223310577, 12234942547, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 225367 := by decide +kernel

def plan : Schedule 3985919673 3989525536 12223310577 12234942547 :=
  .leaf slice bounds.1

end Direct300.S1051
