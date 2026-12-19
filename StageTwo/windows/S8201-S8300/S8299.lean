import Direct300.Schedule

namespace Direct300.S8299

def slice : Slice := ⟨28584430802, 28587720670, 96620310451, 96631954401, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205617 := by decide +kernel

def plan : Schedule 28584430802 28587720670 96620310451 96631954401 :=
  .leaf slice bounds.1

end Direct300.S8299
