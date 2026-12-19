import Direct300.Schedule

namespace Direct300.S6928

def slice : Slice := ⟨24056961562, 24060277137, 80656455818, 80668099767, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207224 := by decide +kernel

def plan : Schedule 24056961562 24060277137 80656455818 80668099767 :=
  .leaf slice bounds.1

end Direct300.S6928
