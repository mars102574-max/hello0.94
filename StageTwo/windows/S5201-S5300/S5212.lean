import Direct300.Schedule

namespace Direct300.S5212

def slice : Slice := ⟨18333777520, 18337134422, 60675438638, 60687082585, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209807 := by decide +kernel

def plan : Schedule 18333777520 18337134422 60675438638 60687082585 :=
  .leaf slice bounds.1

end Direct300.S5212
