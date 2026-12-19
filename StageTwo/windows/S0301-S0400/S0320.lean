import Direct300.Schedule

namespace Direct300.S0320

def slice : Slice := ⟨1287929464, 1291757257, 3718020459, 3729680725, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 239238 := by decide +kernel

def plan : Schedule 1287929464 1291757257 3718020459 3729680725 :=
  .leaf slice bounds.1

end Direct300.S0320
