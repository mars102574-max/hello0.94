import Direct300.Schedule

namespace Direct300.S1820

def slice : Slice := ⟨6723059332, 6726578502, 21176458135, 21188103143, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219949 := by decide +kernel

def plan : Schedule 6723059332 6726578502 21176458135 21188103143 :=
  .leaf slice bounds.1

end Direct300.S1820
