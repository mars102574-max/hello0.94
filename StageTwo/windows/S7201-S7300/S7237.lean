import Direct300.Schedule

namespace Direct300.S7237

def slice : Slice := ⟨25080504426, 25083813752, 84254436185, 84266080132, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206833 := by decide +kernel

def plan : Schedule 25080504426 25083813752 84254436185 84266080132 :=
  .leaf slice bounds.1

end Direct300.S7237
