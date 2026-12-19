import Direct300.Schedule

namespace Direct300.S8950

def slice : Slice := ⟨30722630506, 30725909737, 104200521517, 104212165466, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204952 := by decide +kernel

def plan : Schedule 30722630506 30725909737 104200521517 104212165466 :=
  .leaf slice bounds.1

end Direct300.S8950
