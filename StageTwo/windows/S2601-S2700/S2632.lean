import Direct300.Schedule

namespace Direct300.S2632

def slice : Slice := ⟨9555316122, 9558776790, 30632205790, 30643850800, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216292 := by decide +kernel

def plan : Schedule 9555316122 9558776790 30632205790 30643850800 :=
  .leaf slice bounds.1

end Direct300.S2632
