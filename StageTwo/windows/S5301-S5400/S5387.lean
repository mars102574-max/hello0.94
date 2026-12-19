import Direct300.Schedule

namespace Direct300.S5387

def slice : Slice := ⟨18920811245, 18924163300, 62713129783, 62724773731, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209504 := by decide +kernel

def plan : Schedule 18920811245 18924163300 62713129783 62724773731 :=
  .leaf slice bounds.1

end Direct300.S5387
