import Direct300.Schedule

namespace Direct300.S8074

def slice : Slice := ⟨27843773395, 27847067151, 94000421835, 94012065786, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205860 := by decide +kernel

def plan : Schedule 27843773395 27847067151 94000421835 94012065786 :=
  .leaf slice bounds.1

end Direct300.S8074
