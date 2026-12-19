import Direct300.Schedule

namespace Direct300.S0279

def slice : Slice := ⟨1130452873, 1134306883, 3239949543, 3251609809, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 240876 := by decide +kernel

def plan : Schedule 1130452873 1134306883 3239949543 3251609809 :=
  .leaf slice bounds.1

end Direct300.S0279
