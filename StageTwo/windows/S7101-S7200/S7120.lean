import Direct300.Schedule

namespace Direct300.S7120

def slice : Slice := ⟨24693176053, 24696487711, 82892094102, 82903738053, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206979 := by decide +kernel

def plan : Schedule 24693176053 24696487711 82892094102 82903738053 :=
  .leaf slice bounds.1

end Direct300.S7120
