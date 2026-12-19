import Direct300.Schedule

namespace Direct300.S8066

def slice : Slice := ⟨27817422717, 27820716614, 93907270239, 93918914192, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 205869 := by decide +kernel

def plan : Schedule 27817422717 27820716614 93907270239 93918914192 :=
  .leaf slice bounds.1

end Direct300.S8066
