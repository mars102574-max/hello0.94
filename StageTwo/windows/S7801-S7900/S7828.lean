import Direct300.Schedule

namespace Direct300.S7828

def slice : Slice := ⟨27032970606, 27036268749, 91136010283, 91147654231, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206134 := by decide +kernel

def plan : Schedule 27032970606 27036268749 91136010283 91147654231 :=
  .leaf slice bounds.1

end Direct300.S7828
