import Direct300.Schedule

namespace Direct300.S0278

def slice : Slice := ⟨1126598171, 1130452873, 3228289275, 3239949543, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 240919 := by decide +kernel

def plan : Schedule 1126598171 1130452873 3228289275 3239949543 :=
  .leaf slice bounds.1

end Direct300.S0278
