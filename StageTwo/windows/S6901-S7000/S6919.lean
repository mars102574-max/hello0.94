import Direct300.Schedule

namespace Direct300.S6919

def slice : Slice := ⟨24027120453, 24030436214, 80551660274, 80563304221, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207236 := by decide +kernel

def plan : Schedule 24027120453 24030436214 80551660274 80563304221 :=
  .leaf slice bounds.1

end Direct300.S6919
