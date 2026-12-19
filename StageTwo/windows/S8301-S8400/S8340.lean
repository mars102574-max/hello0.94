import Direct300.Schedule

namespace Direct300.S8340

def slice : Slice := ⟨28719301440, 28722590611, 97097712379, 97109356327, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205574 := by decide +kernel

def plan : Schedule 28719301440 28722590611 97097712379 97109356327 :=
  .leaf slice bounds.1

end Direct300.S8340
