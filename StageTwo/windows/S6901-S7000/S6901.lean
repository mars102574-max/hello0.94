import Direct300.Schedule

namespace Direct300.S6901

def slice : Slice := ⟨23967433192, 23970749328, 80342069182, 80353713133, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207259 := by decide +kernel

def plan : Schedule 23967433192 23970749328 80342069182 80353713133 :=
  .leaf slice bounds.1

end Direct300.S6901
