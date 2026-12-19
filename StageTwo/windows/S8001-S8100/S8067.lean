import Direct300.Schedule

namespace Direct300.S8067

def slice : Slice := ⟨27820716614, 27824010492, 93918914192, 93930558140, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205868 := by decide +kernel

def plan : Schedule 27820716614 27824010492 93918914192 93930558140 :=
  .leaf slice bounds.1

end Direct300.S8067
