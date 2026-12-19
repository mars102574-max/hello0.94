import Direct300.Schedule

namespace Direct300.S9041

def slice : Slice := ⟨31020976519, 31024254330, 105260120911, 105271764860, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204864 := by decide +kernel

def plan : Schedule 31020976519 31024254330 105260120911 105271764860 :=
  .leaf slice bounds.1

end Direct300.S9041
