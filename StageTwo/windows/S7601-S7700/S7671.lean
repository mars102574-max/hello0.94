import Direct300.Schedule

namespace Direct300.S7671

def slice : Slice := ⟨26514935444, 26518236467, 89307910224, 89319554174, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206314 := by decide +kernel

def plan : Schedule 26514935444 26518236467 89307910224 89319554174 :=
  .leaf slice bounds.1

end Direct300.S7671
