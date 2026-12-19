import Direct300.Schedule

namespace Direct300.S8167

def slice : Slice := ⟨28150017953, 28153310087, 95083309133, 95094953080, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205759 := by decide +kernel

def plan : Schedule 28150017953 28153310087 95083309133 95094953080 :=
  .leaf slice bounds.1

end Direct300.S8167
