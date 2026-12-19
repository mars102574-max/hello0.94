import Direct300.Schedule

namespace Direct300.S7026

def slice : Slice := ⟨24381790008, 24385103569, 81797562859, 81809206807, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207098 := by decide +kernel

def plan : Schedule 24381790008 24385103569 81797562859 81809206807 :=
  .leaf slice bounds.1

end Direct300.S7026
