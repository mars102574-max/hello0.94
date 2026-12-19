import Direct300.Schedule

namespace Direct300.S8533

def slice : Slice := ⟨29353800351, 29357086294, 99344994615, 99356638563, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205372 := by decide +kernel

def plan : Schedule 29353800351 29357086294 99344994615 99356638563 :=
  .leaf slice bounds.1

end Direct300.S8533
