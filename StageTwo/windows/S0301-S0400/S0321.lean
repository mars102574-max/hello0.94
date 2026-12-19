import Direct300.Schedule

namespace Direct300.S0321

def slice : Slice := ⟨1291757257, 1295584458, 3729680725, 3741340992, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 239201 := by decide +kernel

def plan : Schedule 1291757257 1295584458 3729680725 3741340992 :=
  .leaf slice bounds.1

end Direct300.S0321
