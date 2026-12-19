import Direct300.Schedule

namespace Direct300.S8298

def slice : Slice := ⟨28581140918, 28584430802, 96608666505, 96620310451, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205618 := by decide +kernel

def plan : Schedule 28581140918 28584430802 96608666505 96620310451 :=
  .leaf slice bounds.1

end Direct300.S8298
