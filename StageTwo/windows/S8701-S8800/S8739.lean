import Direct300.Schedule

namespace Direct300.S8739

def slice : Slice := ⟨30030358866, 30033641450, 101743648191, 101755292139, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205162 := by decide +kernel

def plan : Schedule 30030358866 30033641450 101743648191 101755292139 :=
  .leaf slice bounds.1

end Direct300.S8739
