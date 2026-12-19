import Direct300.Schedule

namespace Direct300.S4148

def slice : Slice := ⟨14744661669, 14748052772, 48286040085, 48297685093, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211944 := by decide +kernel

def plan : Schedule 14744661669 14748052772 48286040085 48297685093 :=
  .leaf slice bounds.1

end Direct300.S4148
