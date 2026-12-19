import Direct300.Schedule

namespace Direct300.S4840

def slice : Slice := ⟨17083000745, 17086368565, 56343889460, 56355533407, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210489 := by decide +kernel

def plan : Schedule 17083000745 17086368565 56343889460 56355533407 :=
  .leaf slice bounds.1

end Direct300.S4840
