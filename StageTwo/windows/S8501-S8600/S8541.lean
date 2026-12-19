import Direct300.Schedule

namespace Direct300.S8541

def slice : Slice := ⟨29380087435, 29383373247, 99438146207, 99449790159, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205364 := by decide +kernel

def plan : Schedule 29380087435 29383373247 99438146207 99449790159 :=
  .leaf slice bounds.1

end Direct300.S8541
