import Direct300.Schedule

namespace Direct300.S4868

def slice : Slice := ⟨17177288195, 17180655162, 56669920042, 56681563989, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210436 := by decide +kernel

def plan : Schedule 17177288195 17180655162 56669920042 56681563989 :=
  .leaf slice bounds.1

end Direct300.S4868
