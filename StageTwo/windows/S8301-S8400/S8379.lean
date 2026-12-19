import Direct300.Schedule

namespace Direct300.S8379

def slice : Slice := ⟨28847566599, 28850855112, 97551826404, 97563470354, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205533 := by decide +kernel

def plan : Schedule 28847566599 28850855112 97551826404 97563470354 :=
  .leaf slice bounds.1

end Direct300.S8379
