import Direct300.Schedule

namespace Direct300.S5681

def slice : Slice := ⟨19905166218, 19908510503, 66136450908, 66148094858, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209018 := by decide +kernel

def plan : Schedule 19905166218 19908510503 66136450908 66148094858 :=
  .leaf slice bounds.1

end Direct300.S5681
