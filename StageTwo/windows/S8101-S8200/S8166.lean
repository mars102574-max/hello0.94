import Direct300.Schedule

namespace Direct300.S8166

def slice : Slice := ⟨28146725801, 28150017953, 95071665182, 95083309133, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205760 := by decide +kernel

def plan : Schedule 28146725801 28150017953 95071665182 95083309133 :=
  .leaf slice bounds.1

end Direct300.S8166
