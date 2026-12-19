import Direct300.Schedule

namespace Direct300.S1981

def slice : Slice := ⟨7288539834, 7292045391, 23051304654, 23062949663, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219098 := by decide +kernel

def plan : Schedule 7288539834 7292045391 23051304654 23062949663 :=
  .leaf slice bounds.1

end Direct300.S1981
