import Direct300.Schedule

namespace Direct300.S3491

def slice : Slice := ⟨12508404696, 12511821845, 40635268891, 40646913899, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213572 := by decide +kernel

def plan : Schedule 12508404696 12511821845 40635268891 40646913899 :=
  .leaf slice bounds.1

end Direct300.S3491
