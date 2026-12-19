import Direct300.Schedule

namespace Direct300.S8173

def slice : Slice := ⟨28169770501, 28173062531, 95153172828, 95164816776, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205752 := by decide +kernel

def plan : Schedule 28169770501 28173062531 95153172828 95164816776 :=
  .leaf slice bounds.1

end Direct300.S8173
