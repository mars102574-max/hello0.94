import Direct300.Schedule

namespace Direct300.S5098

def slice : Slice := ⟨17950904289, 17954264445, 59348028406, 59359672354, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210010 := by decide +kernel

def plan : Schedule 17950904289 17954264445 59348028406 59359672354 :=
  .leaf slice bounds.1

end Direct300.S5098
