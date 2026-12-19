import Direct300.Schedule

namespace Direct300.S9315

def slice : Slice := ⟨31918522710, 31921796338, 108450563048, 108462206998, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204602 := by decide +kernel

def plan : Schedule 31918522710 31921796338 108450563048 108462206998 :=
  .leaf slice bounds.1

end Direct300.S9315
