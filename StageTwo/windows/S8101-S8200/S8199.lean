import Direct300.Schedule

namespace Direct300.S8199

def slice : Slice := ⟨28255357680, 28258649261, 95455915514, 95467559462, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205724 := by decide +kernel

def plan : Schedule 28255357680 28258649261 95455915514 95467559462 :=
  .leaf slice bounds.1

end Direct300.S8199
